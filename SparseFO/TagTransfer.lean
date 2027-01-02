module
public import SparseFO.TagCodes

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J : Type} {n m : ℕ}
    {D : PoolData L X}

variable {u : I → Bare (PoolLang L) Unit} (c : ∀ i, TagCode D (u i)) [Finite I]

theorem read_joint (f : TagSlots c → J) (g : I → J) :
    FamilyTest D (fun o v => ∀ i, RuleGraph (D o) (c i).graph
      (fun l => v (f ⟨i,l⟩)) (v (g i))) := by
  apply ft_all
  intro i
  apply ft_congr (ft_pre (ft_test D (c i).graph)
    (Sum.elim (fun l => f ⟨i,l⟩) (fun _ => g i)))
  intro o v
  have e : v ∘ Sum.elim (fun l => f ⟨i,l⟩) (fun _ : Unit => g i) =
      Sum.elim (fun l => v (f ⟨i,l⟩)) (Point (v (g i))) := by funext k; cases k <;> rfl
  rw [e]; rfl

theorem read_down {A : ∀ o, StructureOn L (X o)} (pull : RealPull A D)
    (p : Bare (PoolLang L) I) :
    FamilyTest A (fun o v => ∃ a, ReadsTags c o v a ∧ Interp (D o) p a) := by
  obtain ⟨q,e⟩ := ft_ex (ft_and (read_joint c Sum.inr Sum.inl)
    (ft_pre (ft_test D p) Sum.inl))
  apply ft_congr (pull q)
  exact fun o v => e o (Sum.inl ∘ v)

variable [∀ k, Countable (L k)] (A : ∀ o, StructureOn L (X o)) (j : ℕ → PoolJob)
    {l : I → Bare (PoolLang L) Unit} (b : ∀ i, TagCode (WholePool A j) (l i))

theorem read_up (p : Bare L (TagSlots b)) :
    FamilyTest (WholePool A j) (fun o v => ∃ a, ReadsTags b o a v ∧ Interp (A o) p a) := by
  obtain ⟨q,t⟩ := real_guard A j p
  apply ft_congr (ft_ex (ft_and (ft_pre (real_block A j (TagSlots b)) Sum.inl)
    (ft_and (read_joint b Sum.inl Sum.inr)
      (ft_pre (ft_test (WholePool A j) q) Sum.inl))))
  intro o v
  have e (a) : Interp (WholePool A j o) q (Sum.inl ∘ a) ↔ Interp (A o) p a := by
    have eq : (fun _ : Empty => (∅ : Finset (X o))) = Empty.elim := funext fun i => i.elim
    simpa only [eq,Interp] using t o a
  constructor
  · rintro ⟨w,⟨a,ha⟩,r,h⟩
    change Sum.inl ∘ a = w at ha
    subst w
    exact ⟨a,r,(e a).mp h⟩
  rintro ⟨a,h,r⟩
  exact ⟨Sum.inl ∘ a,⟨_,rfl⟩,h,(e _).mpr r⟩

def RootCode : TagCode (WholePool A j) (GroundTag L) where
  slot := Unit
  graph := .eq (.inl ()) (.inr ())
  typed := fun o _ _ e => (ground_tag A j o _).mpr ⟨_,Eq.symm e⟩
  onto := by
    intro o x h
    obtain ⟨a,rfl⟩ := (ground_tag A j o _).mp h
    exact ⟨Point a,rfl⟩
  single := fun _ _ _ _ h g => (Eq.symm h).trans g

theorem tag_codes {p} (h : LegalTag (RealFamily (WholePool A j)) (GroundTag L) p) :
    Nonempty (TagCode (WholePool A j) p) := by
  induction h with
  | base => exact ⟨RootCode A j⟩
  | lists l p r g _ _ _ typed _ law ih =>
    exact ⟨JoinedCode (u := fun _ => l) (fun _ => ih.some)
      (fun o => law _ _ (family_mem _ o)) (fun o => typed _ _ (family_mem _ o))⟩
  | pairs l r b g _ _ _ typed law il ir =>
    let v : TwoRoles → Bare (PoolLang L) Unit := Sum.elim (fun _ => l) (fun _ => r)
    let d : ∀ i, TagCode (WholePool A j) (v i) := fun i => by
      cases i
      · exact il.some
      exact ir.some
    refine ⟨JoinedCode d (fun o => law _ _ (family_mem _ o)) ?_⟩
    intro o a ha i
    have e := typed _ _ (family_mem _ o) (a (.inl ())) (a (.inr ())) (by
      rwa [show AtTwo (a (.inl ())) (a (.inr ())) = a by funext k; cases k <;> rfl])
    cases i
    · exact e.1
    exact e.2

end
end SparseFO
