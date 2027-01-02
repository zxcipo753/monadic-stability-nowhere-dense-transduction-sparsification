module
public import SparseFO.Prediction
public import SparseFO.RowQuotients

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L T : ℕ → Type} {I U B X : Type} {K : Structures L}
  {D : StructureOn L X} {o : Observation L T U B I}

def BadPair (o : Observation L T U B I) (D : StructureOn L X) (e : ExceptionCode K I)
    (x y : X) := Interp D (o.role e.val.1) (Point x) ∧ Interp D (o.role e.val.2.1) (Point y) ∧
      AtPair D (FinTest e.val.2.2) x y

abbrev PairVertex (o : Observation L T U B I) (D : StructureOn L X) (e : ExceptionCode K I) :=
  {p : X × X // BadPair o D e p.1 p.2}

theorem bad_pair_sparse (o : Observation L T U B I) (e : ExceptionCode K I) :
    ∃ n, 0 < n ∧ ∀ (X : Type) (D : StructureOn L X), K X D → ¬ RectangleOf (BadPair o D e) n := by
  obtain ⟨n,pos,ban⟩ := e.property.2
  refine ⟨n,pos,?_⟩
  rintro X D mem ⟨x,y,ix,iy,t⟩
  exact ban X D mem ⟨x,y,ix,iy,fun i j => (t i j).2.2⟩

theorem sparse_projections (o : Observation L T U B I) (D : StructureOn L X) (e : ExceptionCode K I) :
    (¬ RectangleOf (fun (p : PairVertex o D e) x => p.val.1 = x) 2) ∧
    (¬ RectangleOf (fun (p : PairVertex o D e) x => p.val.2 = x) 2) :=
  ⟨functional_link _,functional_link _⟩

def Projects {e : ExceptionCode K I} (p : PairVertex o D e) (x : I → X) :=
  p.val.1 = x e.val.1 ∧ p.val.2 = x e.val.2.1

theorem exception_vertex (e : ExceptionCode K I) {x : I → X} (m : OnRoles o D x) :
    Exceptional D x e ↔ ∃! p : PairVertex o D e, Projects p x := by
  constructor
  · intro hit
    refine ⟨⟨(x _,x _),m _,m _,hit⟩,⟨rfl,rfl⟩,fun p hp => ?_⟩
    exact Subtype.ext (Prod.ext hp.1 hp.2)
  rintro ⟨p,⟨a,b⟩,_⟩
  unfold Exceptional
  rw [← a,← b]
  exact p.property.2.2

variable [Fintype I] [DecidableEq I]

def OtherRoles (e : ExceptionCode K I) := (univ.erase e.val.1).erase e.val.2.1

theorem pair_arity (e : ExceptionCode K I) :
    1 + (OtherRoles e).card + 1 = Fintype.card I := by
  have m : e.val.2.1 ∈ univ.erase e.val.1 := mem_erase.mpr ⟨e.property.1.symm,mem_univ _⟩
  have a := card_erase_add_one m
  have b := card_erase_add_one (mem_univ e.val.1)
  rw [card_univ] at b
  unfold OtherRoles
  omega

def RestorePair {e : ExceptionCode K I} (p : PairVertex o D e) (u : ↥(OtherRoles e) → X)
    (j : I) : X :=
  if a : j = e.val.1 then p.val.1 else
  if b : j = e.val.2.1 then p.val.2 else
  u ⟨j,mem_erase.mpr ⟨b,mem_erase.mpr ⟨a,mem_univ _⟩⟩⟩

theorem pair_restores {e : ExceptionCode K I} {p : PairVertex o D e} {x : I → X}
    (m : Projects p x) : RestorePair p (fun j => x j) = x := by
  funext j
  unfold RestorePair
  split
  · rename_i a
    exact m.1.trans (congrArg x a.symm)
  split
  · rename_i b
    exact m.2.trans (congrArg x b.symm)
  exact rfl

def RestrictedAnswer (o : Observation L T U B I) (D : StructureOn L X) (e : ExceptionCode K I)
    (p : PairVertex o D e) (u : ↥(OtherRoles e) → X) := Interp D o.relation (RestorePair p u)

abbrev PairReaders (o : Observation L T U B I) (D : StructureOn L X)
    (s : Finset (ExceptionCode K I)) :=
  ∀ e : ↥s, PairVertex o D e.val → (↥(OtherRoles e.val) → X) → Prop

def GuardedAnswer {s : Finset (ExceptionCode K I)} (Q : Bare T I)
    (read : PairReaders o D s) (x : I → X) :=
  ((¬ ∃ e : ↥s, ∃ p : PairVertex o D e.val, Projects p x) ∧ Expressed (ExpansionOf o D) Q x) ∨
    ∃ e : ↥s, ∃ p : PairVertex o D e.val, Projects p x ∧ read e p (fun j => x j)

theorem assemble_guards {s : Finset (ExceptionCode K I)} {Q : Bare T I} {x : I → X}
    (m : OnRoles o D x) (good : (∀ e ∈ s, ¬ Exceptional D x e) →
      (Interp D o.relation x ↔ Expressed (ExpansionOf o D) Q x))
    (read : PairReaders o D s)
    (exactRead : ∀ e p u, OnRoles o D (RestorePair p u) →
      (read e p u ↔ RestrictedAnswer o D e.val p u)) :
    GuardedAnswer Q read x ↔ Interp D o.relation x := by
  have answer (e : ↥s) (p : PairVertex o D e.val) (hp : Projects p x) :
      read e p (fun j => x j) ↔ Interp D o.relation x := by
    rw [exactRead e p _ (by rw [pair_restores hp]; exact m)]
    unfold RestrictedAnswer
    rw [pair_restores hp]
  by_cases hit : ∃ e : ↥s, ∃ p : PairVertex o D e.val, Projects p x
  · obtain ⟨e,p,hp⟩ := hit
    constructor
    · rintro (⟨no,_⟩|⟨f,v,hv,h⟩)
      · exact (no ⟨e,p,hp⟩).elim
      exact (answer f v hv).mp h
    exact fun h => Or.inr ⟨e,p,hp,(answer e p hp).mpr h⟩
  have clear (e) (he : e ∈ s) (h : Exceptional D x e) : False :=
    hit ⟨⟨e,he⟩,((exception_vertex e m).mp h).exists⟩
  constructor
  · rintro (⟨_,h⟩|⟨f,v,hv,_⟩)
    · exact (good clear).mpr h
    exact (hit ⟨f,v,hv⟩).elim
  exact fun h => Or.inl ⟨hit,(good clear).mp h⟩

theorem prediction_with_guards [Nontrivial I] [Finite B] [∀ n, Countable (L n)]
    (closed : LimitClosed K)
    (charts : ∀ (X : Type) (D : StructureOn L X), K X D → ChartModels D)
    (records : ∀ (X : Type) (D : StructureOn L X), K X D → Encodes o D) :
    ∃ s : Finset (ExceptionCode K I), ∃ Q : Bare T I, ∀ (X : Type) (D : StructureOn L X),
      K X D → ∀ read : PairReaders o D s,
      (∀ e p u, OnRoles o D (RestorePair p u) → (read e p u ↔ RestrictedAnswer o D e.val p u)) →
      ∀ x, OnRoles o D x → (GuardedAnswer Q read x ↔ Interp D o.relation x) := by
  obtain ⟨s,Q,good⟩ := finite_prediction closed charts records
  exact ⟨s,Q,fun X D h read ok x m => assemble_guards m (good X D h x m) read ok⟩

end
end SparseFO
