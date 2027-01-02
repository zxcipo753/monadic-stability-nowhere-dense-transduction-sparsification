module
public import SparseFO.ViewUnion

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L T V : ℕ → Type} {U B I X Y : Type} {K : Structures L}
  {D : StructureOn L X} {o : Observation L T U B I}
  [Fintype I] [DecidableEq I] {s : Finset (ExceptionCode K I)}
  {k : GuardKit V T s} {E : StructureOn V Y}

/-- Conditions on the union only concern the old summand, the two
stored projection relations and the lower-arity decoders. -/
structure GuardUnion (o : Observation L T U B I) (D : StructureOn L X)
    (k : GuardKit V T s) (E : StructureOn V Y) where
  put : X → Y
  aux : ∀ e : ↥s, PairVertex o D e.val → Y
  keep : SameView (ExpansionOf o D) ⟨Y,E,k.parent⟩ put
  ports : ∀ e y x, OnRoles o D x → (PortLinks k E e y (put ∘ x) ↔
    ∃ p : PairVertex o D e.val, Projects p x ∧ aux e p = y)
  children : ∀ e p u, OnRoles o D (RestorePair p u) →
    (SubValue k E e (aux e p) (put ∘ u) ↔ RestrictedAnswer o D e.val p u)

theorem guard_compiles (g : GuardUnion o D k E) (record : Encodes o D)
    (Q : Bare T I) (x : I → X) (m : OnRoles o D x)
    (good : (∀ e ∈ s, ¬ Exceptional D x e) →
      (Interp D o.relation x ↔ Expressed (ExpansionOf o D) Q x)) :
    Interp E (VisibleGuard k Q) (g.put ∘ x) ↔ Interp D o.relation x := by
  let read : PairReaders o D s := fun e p u => SubValue k E e (g.aux e p) (g.put ∘ u)
  rw [visible_guard]
  apply Iff.trans _ (assemble_guards m good read g.children)
  apply or_congr
  · apply and_congr _ (same_visible g.keep Q x (fun i => record.publicRole _ _ (m i))).symm
    apply not_congr
    refine exists_congr fun e => ?_
    constructor
    · rintro ⟨y,t⟩
      obtain ⟨p,h,_⟩ := (g.ports e y x m).mp t
      exact ⟨p,h⟩
    rintro ⟨p,h⟩
    exact ⟨_,(g.ports _ _ x m).mpr ⟨p,h,rfl⟩⟩
  refine exists_congr fun e => ?_
  constructor
  · rintro ⟨y,t,r⟩
    obtain ⟨p,h,rfl⟩ := (g.ports e y x m).mp t
    exact ⟨p,h,r⟩
  rintro ⟨p,h,r⟩
  exact ⟨_,(g.ports _ _ x m).mpr ⟨p,h,rfl⟩,r⟩

theorem uniform_guards [Nontrivial I] [Finite B] [∀ n, Countable (L n)]
    (closed : LimitClosed K)
    (charts : ∀ (X : Type) (D : StructureOn L X), K X D → ChartModels D)
    (records : ∀ (X : Type) (D : StructureOn L X), K X D → Encodes o D) :
    ∃ s : Finset (ExceptionCode K I), ∀ (V : ℕ → Type) (k : GuardKit V T s),
      ∃ F : Bare V I, ∀ (X : Type) (D : StructureOn L X), K X D →
      ∀ (Y : Type) (E : StructureOn V Y) (g : GuardUnion o D k E) (x : I → X),
        OnRoles o D x → (Interp E F (g.put ∘ x) ↔ Interp D o.relation x) := by
  obtain ⟨s,Q,good⟩ := finite_prediction closed charts records
  exact ⟨s,fun _ kit => ⟨VisibleGuard kit Q,fun _ _ h _ _ g x m =>
    guard_compiles g (records _ _ h) Q x m (good _ _ h x m)⟩⟩

end
end SparseFO
