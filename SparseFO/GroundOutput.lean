module
public import SparseFO.GroundPanels
public import SparseFO.WordDecoder

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J : Type} {n m : ℕ}
    {D : PoolData L X}

variable (O : ∀ o, X o → X o → Prop)

variable [∀ k, Countable (L k)] [∀ o, Nonempty (X o)] [∀ o, Finite (X o)]
    (A : ∀ o, StructureOn L (X o)) (low : SingletonBounds (RealFamily A))
include low

theorem ground_output (j : ℕ → PoolJob) {s : InputPanel (WholePool A j)}
    {i : IndexTag s} (lab : (LabelAt s.1 i).val = GroundTag L) {p} (read : GroundReads A j s p) :
    ContainsCopy (GroundReader i p) (WireClass (PanelSource O i))
      (RealFamily (fun o => LineData (A o) (O o))) := by
  rintro _ _ ⟨o,e⟩
  cases e
  let F := WholePool A j
  let Z := NamedPoint s (F o)
  let _ : Finite Z := panel_finite A low j s o
  let _ := Fintype.ofFinite Z
  let f := GroundEntry A j i lab o
  let a := f Classical.ofNonempty
  let paint : PublicName s ⊕ L 0 → Finset Z :=
    Sum.elim (FactColors (TaggedFacts s (F o))) (fun r => if A o 0 r Fin.elim0 then {a} else ∅)
  let b : X o → Fin 1 × Z := fun x => (0,f x)
  refine ⟨_,_,⟨_,_,⟨o,rfl⟩,rfl⟩,paint,b,?_,?_,?_⟩
  · intro x y h
    exact Sum.inl.inj (congrArg (fun t : Fin 1 × Z => t.2.val.2) h)
  · intro l z
    constructor
    · intro h
      have t : z.val.1 = i := (mem_filter.mp h).2
      have u : InsideTag (F o) (GroundTag L) z.val.2 := by rw [← lab,← t]; exact z.property
      obtain ⟨x,e⟩ := (ground_tag A j o _).mp u
      exact ⟨x,Prod.ext (Subsingleton.elim _ _) (Subtype.ext (Prod.ext t.symm e.symm))⟩
    rintro ⟨x,h⟩
    exact mem_filter.mpr ⟨mem_univ _,congrArg (fun t : Fin 1 × Z => t.2.val.1) h.symm⟩
  rintro n (r|⟨k,l⟩) v
  · cases n with
    | zero =>
      change (∃ w : Unit → Z, w () ∈ (if A o 0 r Fin.elim0 then ({a} : Finset Z) else ∅)) ↔
        A o 0 r v
      rw [Subsingleton.elim v Fin.elim0]
      split
      · rename_i h; exact iff_of_true ⟨Point a,mem_singleton_self _⟩ h
      rename_i h; simp [h]
    | succ n =>
      exact (wire_query (TaggedFacts s (F o)) (OnNamed i (OnGround (O o))) (p n r)
        (f ∘ v)).trans (read n r o v _ rfl)
  cases n with
  | zero => exact k.elim0
  | succ n =>
    change OnNamed i (OnGround (O o)) (f (v k)) (f (v l)) ↔ O o (v k) (v l)
    constructor
    · rintro ⟨_,_,x,y,h,g,t⟩
      have u : v k = x := Sum.inl.inj h
      have w : v l = y := Sum.inl.inj g
      rwa [u,w]
    exact fun t => ⟨rfl,rfl,_,_,rfl,rfl,t⟩

theorem relational_cover [Finite (Σ k, L k)] (ord : ∀ o, ForestOrder (O o))
    (dep : MatrixLow (RealFamily (fun o => LineData (A o) (O o))) 1 1)
    {R : ℕ → Type} {P : Type} [Finite P] {c : ℕ} (pc : 0 < c)
    {T : CopyScheme (LineLang L) R P c} {H : Structures R}
    (via : ContainsCopy T (RealFamily (fun o => LineData (A o) (O o))) H) :
    SparseOrderCover H := by
  obtain ⟨j,fair⟩ := repeat_jobs
  obtain ⟨s,i,lab,p,read⟩ := ground_panel A j fair low
  obtain ⟨d,h⟩ := tagged_bounds s
  have valid : ∀ Y G R, PanelSource O i Y G R → Finite Y ∧ ForestOrder R := by
    rintro _ _ _ ⟨o,e⟩
    cases e
    exact ⟨panel_finite A low j s o,on_named_order i (ground_order (ord o))⟩
  have ban : ∀ Y G R, PanelSource O i Y G R → ∀ b, ¬ RectangleOf (G b) d := by
    rintro _ _ _ ⟨o,e⟩
    cases e
    exact h _ _ (theory_contains _ o)
  have := finite_arity L 0
  exact wires_to_sparse pc valid (source_dependent O (joint_omission O A j dep) i) d ban
    (chain_cover (ground_output O A low j lab read) via)

end
end SparseFO
