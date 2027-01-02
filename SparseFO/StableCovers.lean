module
public import SparseFO.LinearCovers

@[expose] public section
open Function
open scoped Classical
namespace SparseFO

variable {L J : ℕ → Type} {X Y P : Type} {H : Structures J} {K : GraphOrderClass}
  {c : ℕ} {E O : X → X → Prop}

abbrev TreeFamily (L : ℕ → Type) :=
  ∀ X : Type, StructureOn L X → (X → X → Prop) → Prop

def JointFamily (A : TreeFamily L) : Structures (LineLang L) :=
  fun X D => ∃ B O, A X B O ∧ D = LineData B O

def PlainFamily (A : TreeFamily L) : Structures L := fun X D => ∃ O, A X D O

def StableOrderCover (H : Structures J) :=
  ∃ (L : ℕ → Type) (_ : Finite (Σ n, L n)) (A : TreeFamily L),
    (∀ X D O, A X D O → Finite X ∧ ForestOrder O) ∧
    SingletonBounds (PlainFamily A) ∧ MonadicallyDependent (JointFamily A) ∧
    ∃ (c : ℕ) (_ : 0 < c) (P : Type) (_ : Finite P) (T : CopyScheme (LineLang L) J P c),
      ContainsCopy T (JointFamily A) H

inductive EdgeOnly : ℕ → Type where
  | edge : EdgeOnly 2

def SingleEdge (E : X → X → Prop) : StructureOn EdgeOnly X
  | _,.edge,v => E (v 0) (v 1)

def EdgeSlots : ∀ n, EdgeOnly n → GraphLang n
  | _,.edge => (0,1)

def OrderedSlots (n : ℕ) : LineLang EdgeOnly n → OrderedLang n :=
  Sum.elim (fun j => (false,EdgeSlots n j)) (fun ij => (true,ij))

def EdgeHosts (K : GraphOrderClass) : TreeFamily EdgeOnly :=
  fun X D O => ∃ E, K X E O ∧ D = SingleEdge E

theorem single_signature : Finite (Σ n, EdgeOnly n) := by
  apply Finite.of_injective (fun _ => ())
  rintro ⟨_,s⟩ ⟨_,t⟩ _
  cases s; cases t; rfl

theorem sparse_single_edge (k : OrderedHosts K) (nd : NowhereDense (ForgetOrder K)) :
    SingletonBounds (PlainFamily (EdgeHosts K)) := by
  intro P _ f
  obtain ⟨n,t⟩ := graph_singletons nd P (RenameRel EdgeSlots f)
  refine ⟨n,?_⟩
  rintro X _ ⟨O,E,m,rfl⟩ M ⟨a,b,w⟩
  have eq : ∀ n r v, AdjacencyData E n (EdgeSlots n r) v ↔ SingleEdge E n r v := by
    intro n r; cases r; exact fun _ => Iff.rfl
  exact t _ _ ⟨E,⟨O,m⟩,k.simple _ _ _ m,rfl⟩ M
    ⟨a,b,fun i j => (rename_rel eq f M _).trans (w i j)⟩

theorem joint_single_edge (k : OrderedHosts K) : MonadicallyDependent (JointFamily (EdgeHosts K)) := by
  apply matrices_dependent
  intro P _ f
  obtain ⟨n,t⟩ := dependent_matrices k.joint P (RenameRel OrderedSlots f)
  refine ⟨n,?_⟩
  rintro X _ ⟨⟨_,O,⟨E,m,rfl⟩,rfl⟩,fin⟩ M ⟨a,b,w⟩
  have eq : ∀ n r v, OrderedData E O n (OrderedSlots n r) v ↔
      LineData (SingleEdge E) O n r v := by
    rintro n (s|s) <;> [cases s; skip] <;> exact fun _ => Iff.rfl
  exact t _ _ ⟨⟨E,O,m,rfl⟩,fin⟩ M ⟨a,b,fun i j => (rename_rel eq f M _).trans (w i j)⟩

def EdgeTranslate : {P V : Type} → RealFO OrderedLang P V → RealFO (LineLang EdgeOnly) P V
  | _,_,.eq i j => .eq i j
  | _,_,.mark q i => .mark q i
  | _,_,.atom (true,i,j) f =>
    .atom (k := 2) (.inr (0,1)) (Fin.cases (f i) (fun _ => f j))
  | _,_,.atom (false,i,j) f =>
    .atom (k := 2) (.inl .edge) (Fin.cases (f i) (fun _ => f j))
  | _,_,.neg p => .neg (EdgeTranslate p)
  | _,_,.conj p q => .conj (EdgeTranslate p) (EdgeTranslate q)
  | _,_,@RealFO.allOf _ _ _ I _ p => .allOf (fun i : I => EdgeTranslate (p i))
  | _,_,@RealFO.ex _ _ _ I _ p => .ex (I := I) (EdgeTranslate p)
  | _,_,.subst g f p => .subst g f (EdgeTranslate p)

theorem edge_translate {V : Type} (p : RealFO OrderedLang P V) (M : P → Finset X) (v : V → X) :
    RealSat (LineData (SingleEdge E) O) (EdgeTranslate p) M v ↔
    RealSat (OrderedData E O) p M v := by
  induction p with
  | eq | mark => exact Iff.rfl
  | atom s _ => rcases s with ⟨(_|_),_,_⟩ <;> exact Iff.rfl
  | neg _ ih => exact not_congr (ih M v)
  | conj _ _ ih jh => exact and_congr (ih M v) (jh M v)
  | allOf _ ih => exact forall_congr' fun i => ih i M v
  | ex _ ih => exact exists_congr fun u => ih M (Sum.elim u v)
  | subst _ _ _ ih => exact ih _ _

def EdgeReader (T : OrderedScheme J P c) : CopyScheme (LineLang EdgeOnly) J P c :=
  ⟨fun i => EdgeTranslate (T.domain i),fun n j a => EdgeTranslate (T.rel n j a)⟩

theorem sparse_to_stable (h : SparseOrderCover H) : StableOrderCover H := by
  obtain ⟨K,k,nd,c,p,P,f,T,t⟩ := h
  refine ⟨EdgeOnly,single_signature,EdgeHosts K,?_,sparse_single_edge k nd,
    joint_single_edge k,c,p,P,f,EdgeReader T,?_⟩
  · rintro X _ O ⟨E,a,rfl⟩
    exact ⟨k.finite _ _ _ a,k.order _ _ _ a⟩
  intro Y D g
  obtain ⟨X,E,O,m,M,e,inj,l,u⟩ := t Y D g
  exact ⟨_,_,⟨_,O,⟨E,m,rfl⟩,rfl⟩,M,e,inj,
    fun i x => (edge_translate _ _ _).trans (l i x),
    fun n j v => (edge_translate _ _ _).trans (u n j v)⟩

theorem matching_to_stable (h : MatchingOrderCover H) : StableOrderCover H :=
  sparse_to_stable (matching_to_sparse h)

theorem stable_cover_dependent (h : StableOrderCover H) : MonadicallyDependent H := by
  obtain ⟨L,_,A,w,_,dep,_,p,_,_,_,t⟩ := h
  apply copy_dependent p dep _ t
  rintro X _ ⟨D,O,m,rfl⟩
  exact (w _ _ _ m).1

end SparseFO
