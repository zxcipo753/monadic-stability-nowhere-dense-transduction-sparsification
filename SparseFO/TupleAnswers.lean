module
public import SparseFO.AnswerOrder

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} {X V I : Type} {n : ℕ} (D : StructureOn L X)

def InDomain (D : StructureOn L X) (u : Bare L Unit) := {x | Interp D u (Point x)}

def ExistsIn [Finite I] (u : Bare L Unit) (f : Bare L (I ⊕ V)) : Bare L V :=
  .ex (I := I) (.conj (.allOf fun i => .subst id (fun _ => .inl i) u) f)

theorem exists_in [Finite I] (u : Bare L Unit) (f : Bare L (I ⊕ V)) (v : V → X) :
    Interp D (ExistsIn u f) v ↔ ∃ a : I → ↥(InDomain D u),
      Interp D f (Sum.elim (Subtype.val ∘ a) v) := by
  constructor
  · rintro ⟨a,h,g⟩
    exact ⟨fun i => ⟨a i,by have r := h i; simp only [RealSat,comp_id] at r; exact r⟩,g⟩
  rintro ⟨a,h⟩
  exact ⟨Subtype.val ∘ a,fun i => by simp only [RealSat,comp_id]; exact (a i).property,h⟩

def PriorTuple (o : Bare L TwoRoles) (a b : Fin n → V) : Bare L V :=
  SomeQuery fun i => .conj (EdgeInstance o (a i) (b i))
    (.allOf fun j : {j // j < i} => .eq (a j.val) (b j.val))

theorem prior_tuple (o : Bare L TwoRoles) (a b : Fin n → V) (v : V → X) :
    Interp D (PriorTuple o a b) v ↔ FirstDifference (· < ·) (AtPair D o) (v ∘ a) (v ∘ b) := by
  rw [PriorTuple,some_query]
  apply exists_congr
  intro i
  refine and_congr (edge_instance D _ _ _ _) ?_
  exact ⟨fun g j p => g ⟨j,p⟩,fun g j => g _ j.property⟩

def TestAt (q : RowQuery L) (a : Fin q.1 → V) (x : V) : Bare L V :=
  .subst id (Sum.elim a (Point x)) (FinTest q.2)

def AnswersAt (q : RowQuery L) (a : Fin q.1 → X) (x : X) :=
  Interp D (FinTest q.2) (Sum.elim a (Point x))

theorem test_at (q : RowQuery L) (a : Fin q.1 → V) (x : V) (v : V → X) :
    Interp D (TestAt q a x) v ↔ AnswersAt D q (v ∘ a) (v x) := by
  have z : v ∘ Sum.elim a (Point x) = Sum.elim (v ∘ a) (Point (v x)) := by
    funext i; cases i <;> rfl
  simp only [Interp,AnswersAt,TestAt,RealSat,comp_id,z]

def BitsEqual (a b : Bare L V) : Bare L V :=
  .conj (.neg (.conj a (.neg b))) (.neg (.conj b (.neg a)))

theorem bits_equal (a b : Bare L V) (v : V → X) :
    Interp D (BitsEqual a b) v ↔ (Interp D a v = Interp D b v) := by
  simp only [Interp,BitsEqual,RealSat,not_and,not_not,eq_iff_iff]
  tauto

def EarlierMatch (o : Bare L TwoRoles) (t : Bare L Unit) (q : RowQuery L)
    (a : Fin q.1 → V) (x y : V) : Bare L V :=
  let r : Fin q.1 → Fin q.1 ⊕ V := Sum.inl
  .neg (ExistsIn t (.conj (PriorTuple o r (Sum.inr ∘ a))
    (.neg (BitsEqual (TestAt q r (.inr x)) (TestAt q r (.inr y))))))

def ParamOrder (t : Bare L Unit) (o : Bare L TwoRoles) :=
  FirstDifference (fun i j : Fin n => i < j)
    (fun x y : ↥(InDomain D t) => AtPair D o x.val y.val)

def AnswerKey (t : Bare L Unit) (q : RowQuery L) (x : X) (a : Fin q.1 → ↥(InDomain D t)) :=
  AnswersAt D q (Subtype.val ∘ a) x

theorem earlier_match (o : Bare L TwoRoles) (t : Bare L Unit) (q : RowQuery L)
    (a : Fin q.1 → V) (x y : V) (v : V → X) (b : Fin q.1 → ↥(InDomain D t))
    (e : v ∘ a = Subtype.val ∘ b) :
    Interp D (EarlierMatch o t q a x y) v ↔
      ∀ z, ParamOrder D t o z b → AnswerKey D t q (v x) z = AnswerKey D t q (v y) z := by
  change (¬ Interp D (ExistsIn t _) v) ↔ _
  rw [exists_in,not_exists]
  apply forall_congr'
  intro z
  change (¬ (Interp D (PriorTuple _ _ _) _ ∧ ¬ Interp D (BitsEqual _ _) _)) ↔ _
  rw [not_and,not_not,prior_tuple,bits_equal,test_at,test_at]
  change (FirstDifference (· < ·) (AtPair D o) (Subtype.val ∘ z) (v ∘ a) → _) ↔ _
  rw [e]
  have u : FirstDifference (· < ·) (AtPair D o) (Subtype.val ∘ z) (Subtype.val ∘ b) ↔
      ParamOrder D t o z b := by
    apply exists_congr; intro i
    apply and_congr Iff.rfl
    exact ⟨fun g j p => Subtype.ext (g j p),fun g j p => congrArg Subtype.val (g j p)⟩
  rw [u]; rfl

end
end SparseFO
