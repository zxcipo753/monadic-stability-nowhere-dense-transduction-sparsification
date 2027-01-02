module
public import SparseFO.LowerLists

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J : Type} {n m : ℕ}
    {D : PoolData L X}

variable {A : ∀ o, StructureOn L (X o)} (pull : RealPull A D)
include pull

theorem lower_pair {u : TwoRoles → Bare (PoolLang L) Unit}
    (c : ∀ i, TagCode D (u i)) (leg : ∀ i, AdmissibleSort A (Describes (c i)))
    (p : Bare (PoolLang L) TwoRoles) (g : Bare (PoolLang L) (TwoRoles ⊕ Unit))
    (typed : ∀ o v, Interp (D o) p v → ∀ i, InsideTag (D o) (u i) (v i))
    {s : ℕ} (ban : ∀ o, ¬ RectangleOf (fun x y => Interp (D o) p (AtTwo x y)) s)
    (law : ∀ o, ImageLaw (D o) p (ExactPair _) g) :
    ∃ z : TagCode D (ImageTag g), AdmissibleSort A (Describes z) := by
  obtain ⟨d,t,h,e⟩ := lower_domain c pull p typed
  refine ⟨JoinedCode c law (lift_typed c h),?_⟩
  rw [join_spec c t h law (SamePicks (SpecOf c)) fun _ _ _ _ _ l r _ _ =>
    (exact_pair _ _ _).trans (picks_eq c l r).symm]
  refine .pair _ d leg t ⟨s,?_⟩
  rintro o ⟨a,ha,eq⟩
  choose v hv tv using fun i j => (e o _).mp (ha i j)
  have left (i j k l) : v i j (.inl ()) = v k l (.inl ()) ↔ i = k :=
    (pick_eq c (hv i j) (hv k l) (.inl ())).symm.trans (eq i j k l).1
  have right (i j k l) : v i j (.inr ()) = v k l (.inr ()) ↔ j = l :=
    (pick_eq c (hv i j) (hv k l) (.inr ())).symm.trans (eq i j k l).2
  apply ban o
  refine ⟨fun i => v i i (.inl ()),fun i => v i i (.inr ()),
    fun i j => (left i i j j).mp,fun i j => (right i i j j).mp,?_⟩
  intro i j
  have q : AtTwo (v i i (.inl ())) (v j j (.inr ())) = v i j := by
    funext k
    cases k
    · exact (left i i i j).mpr rfl
    exact (right j j i j).mpr rfl
  rw [q]; exact tv i j

omit pull in
theorem lower_sort [∀ k, Countable (L k)] (A : ∀ o, StructureOn L (X o)) (j : ℕ → PoolJob)
    (h : RealPull A (WholePool A j)) {p}
    (leg : LegalTag (RealFamily (WholePool A j)) (GroundTag L) p) :
    ∃ z : TagCode (WholePool A j) p, AdmissibleSort A (Describes z) := by
  induction leg with
  | base => exact ⟨RootCode A j,by rw [root_spec]; exact .real⟩
  | lists _ p r g _ pos sz ty recov law ih =>
    obtain ⟨b,e⟩ := ih
    exact lower_list h b e p r g pos sz (fun o => ty _ _ (family_mem _ o))
      (fun o => recov _ _ (family_mem _ o)) (fun o => law _ _ (family_mem _ o))
  | pairs l r p g _ _ ban ty law il ir =>
    obtain ⟨s,t⟩ := ban
    obtain ⟨a,ha⟩ := il
    obtain ⟨b,hb⟩ := ir
    let u : TwoRoles → Bare (PoolLang L) Unit := Sum.elim (fun _ => l) (fun _ => r)
    let c : ∀ i, TagCode (WholePool A j) (u i) := fun i => by
      cases i
      · exact a
      exact b
    refine lower_pair h c ?_ p g ?_ (fun o => t _ _ (family_mem _ o))
      (fun o => law _ _ (family_mem _ o))
    · rintro (_|_)
      · exact ha
      exact hb
    intro o v e i
    have q := ty _ _ (family_mem _ o) (v (.inl ())) (v (.inr ())) (by
      rwa [show AtTwo (v (.inl ())) (v (.inr ())) = v by funext k; cases k <;> rfl])
    cases i
    · exact q.1
    exact q.2

end
end SparseFO
