module
public import SparseFO.RecipePanel

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J : Type} {n m : ℕ}
    {D : PoolData L X}

variable {s : BuiltPanel D}

abbrev PanelCodes (s : BuiltPanel D) := ∀ i : IndexTag s, TagCode D (LabelAt s.1 i).val

def ReadsGround (c : PanelCodes s) (i : IndexTag s) :=
  ∀ o x y, ReadsTag (c i) o (fun _ => x) y ↔ y = .inl x

theorem choose_panel_codes [∀ k, Countable (L k)] (A : ∀ o, StructureOn L (X o))
    (j : ℕ → PoolJob) {s : BuiltPanel (WholePool A j)} (i : IndexTag s)
    (e : (LabelAt s.1 i).val = GroundTag L) : ∃ c : PanelCodes s, ReadsGround c i := by
  have ex (p) (h : ConstructedTag (WholePool A j) p) :
      ∃ c : TagCode (WholePool A j) p, p = GroundTag L →
        ∀ o x y, ReadsTag c o (fun _ => x) y ↔ y = .inl x := by
    by_cases t : p = GroundTag L
    · subst p
      exact ⟨RootCode A j,fun _ _ _ _ => eq_comm⟩
    obtain ⟨_,h⟩ := h
    exact ⟨(tag_codes A j (built_tag h).1).some,fun a => (t a).elim⟩
  choose c t using fun k : IndexTag s => ex _ (LabelAt s.1 k).property
  exact ⟨c,t _ e⟩

variable (c : PanelCodes s)

abbrev PadWidth := Fin (EnumSize (Σ i, (c i).slot) + 1)
def PadSlot (i : IndexTag s) (j : (c i).slot) : PadWidth c := (IndexEnum _ ⟨i,j⟩).succ
def TrimPad {o : Ω} (i : IndexTag s) (a : PadWidth c → X o) :=
  fun k => a (PadSlot c i k)

def PadReads (o : Ω) (i : IndexTag s) (a : PadWidth c → X o) (x) :=
  ReadsTag (c i) o (TrimPad c i a) x

theorem pad_onto (o : Ω) [Nonempty (X o)] (i : IndexTag s) (x)
    (h : InsideTag (D o) (LabelAt s.1 i).val x) :
    ∃ a, PadReads c o i a x := by
  obtain ⟨w,t⟩ := (c i).onto o _ h
  let f : (c i).slot → PadWidth c := fun k => PadSlot c i k
  have inj : Injective f := by
    intro k l e
    exact eq_of_heq (Sigma.mk.inj ((IndexEnum _).injective (Fin.succ_injective _ e))).2
  exact ⟨extend f w (fun _ => Classical.ofNonempty),by
    unfold PadReads
    rw [show TrimPad c i (extend f w (fun _ => Classical.ofNonempty)) = w from
      funext fun k => inj.extend_apply w _ k]; exact t⟩

variable {A : ∀ o, StructureOn L (X o)} (pull : RealPull A D)
include pull

theorem pad_live (i : IndexTag s) :
    FamilyTest A (fun o a => ∃ x, PadReads c o i a x) := by
  let p : Bare (PoolLang L) (c i).slot := .ex (I := Unit) (.subst id Sum.swap (c i).graph)
  apply ft_congr (ft_pre (pull p) (fun k => PadSlot c i k))
  intro o a
  have t (w : Unit → UniverseAt (X o)) :
      Sum.elim w (Sum.inl ∘ TrimPad c i a) ∘ Sum.swap =
        Sum.elim (Sum.inl ∘ TrimPad c i a) (Point (w ())) := by funext j; cases j <;> rfl
  change (∃ w : Unit → UniverseAt (X o), Interp (D o) (c i).graph
    (Sum.elim w (Sum.inl ∘ TrimPad c i a) ∘ Sum.swap)) ↔ _
  simp only [t]
  exact ⟨fun ⟨w,e⟩ => ⟨_,e⟩,fun ⟨x,e⟩ => ⟨Point x,e⟩⟩

theorem pad_same (i : IndexTag s) :
    FamilyTest A (fun o (a : PadWidth c ⊕ PadWidth c → _) =>
      ∃ x, PadReads c o i (a ∘ Sum.inl) x ∧ PadReads c o i (a ∘ Sum.inr) x) := by
  let t : TwoRoles → IndexTag s := fun _ => i
  let b := fun k => c (t k)
  let f : TagSlots b → PadWidth c ⊕ PadWidth c :=
    fun u => Sum.elim (fun _ => Sum.inl (PadSlot c i u.2)) (fun _ => .inr (PadSlot c i u.2)) u.1
  apply ft_congr (ft_pre (read_down b pull (.eq (.inl ()) (.inr ()))) f)
  intro o a
  constructor
  · rintro ⟨v,g,e⟩
    change v (.inl ()) = v (.inr ()) at e
    exact ⟨v (.inl ()),g (.inl ()),by rw [e]; exact g (.inr ())⟩
  rintro ⟨x,h,g⟩
  refine ⟨fun _ => x,?_,rfl⟩
  rintro (_|_)
  · exact h
  exact g

end
end SparseFO
