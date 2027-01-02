module
public import SparseFO.RulePartition

@[expose] public section
open Function Set
open scoped Classical
namespace SparseFO
variable {L : ℕ → Type} {X I J : Type} {D : StructureOn L X} {M : Set X}
    {x : I → X} {y : J → X} {z : X} {R : (I → X) → (J → X) → X → Prop}

/-- Rows are drawn first. At a new row we can avoid every older row,
keeping the column fixed. Older indices are larger in the finished list. -/
def RowReady (R : (I → X) → (J → X) → X → Prop) {n : ℕ}
    (a : Fin n → I → X) (y : J → X) (i : Fin n) (w : X) :=
  R (a i) y w ∧ ∀ k, i < k → ¬ R (a k) y w

theorem rows_ready [Finite I] (fs : FinSatOver D M x y)
    (r : TernaryOver D M R) (hit : R x y z)
    (miss : ∀ b, InBase M b → ¬ R b y z) (n : ℕ) :
    ∃ a : Fin n → I → X, (∀ i, InBase M (a i)) ∧ ∀ i, ∃ w, RowReady R a y i w := by
  induction n with
  | zero => exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨a,ha,g⟩ := ih
    let T := fun (b : I → X) (v : J → X) => ∃ u : Unit → X,
      R b v (u ()) ∧ ∀ i, ¬ R (a i) v (u ())
    have ht : BinaryOver D M T := by
      apply over_ex (J := Unit) (R := fun u : Unit ⊕ (I ⊕ J) → X =>
        R (fun i => u (.inr (.inl i))) (fun j => u (.inr (.inr j))) (u (.inl ())) ∧
        ∀ i, ¬ R (a i) (fun j => u (.inr (.inr j))) (u (.inl ())))
      apply over_and r
      apply over_all
      intro i
      exact over_not (over_fix (J := Unit ⊕ (I ⊕ J)) r (Sum.elim (fun _ => .inr (.inl ()))
        (Sum.elim Sum.inl (fun j => .inr (.inr (.inr j))))) (ha i))
    obtain ⟨b,hb,u,p,q⟩ := fs T ht ⟨Point z,hit,fun i => miss _ (ha i)⟩
    refine ⟨Fin.cons b a,Fin.cases hb ha,?_⟩
    intro i
    cases i using Fin.cases with
    | zero =>
      refine ⟨u (),p,?_⟩
      intro k e
      cases k using Fin.cases with
      | zero => exact (lt_irrefl _ e).elim
      | succ j => exact q j
    | succ j =>
      obtain ⟨w,s,t⟩ := g j
      refine ⟨w,s,?_⟩
      intro k e
      cases k using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ e).elim
      | succ k => exact t _ (Fin.succ_lt_succ_iff.mp e)

theorem fixed_row [Finite I] (r : TernaryOver D M R) (hx : InBase M x)
    {V : Type} (f : J → V) (i : V) :
    Over D M (fun a => R x (a ∘ f) (a i)) :=
  over_fix r (Sum.elim (fun _ => .inr i)
    (Sum.elim Sum.inl (fun j => .inr (f j)))) hx

theorem witness_array [Finite I] [Finite J] (el : ElementaryBase D M)
    (fs : FinSatOver D M x y) (r : TernaryOver D M R) (hit : R x y z)
    (miss : ∀ b, InBase M b → ¬ R b y z)
    (both : ∀ b, InBase M b → ∀ w ∈ M, ¬ R b y w) (n m : ℕ) :
    ∃ (a : Fin n → I → X) (b : Fin m → J → X) (c : Fin n → Fin m → X),
    (∀ i j, c i j ∈ M) ∧ ∀ i j, RowReady R a (b j) i (c i j) ∧
      ∀ l, l < j → ¬ R (a i) (b l) (c i j) := by
  obtain ⟨a,ha,g⟩ := rows_ready fs r hit miss n
  refine ⟨a,?_⟩
  induction m with
  | zero => exact ⟨Fin.elim0,fun _ => Fin.elim0,fun _ j => j.elim0,fun _ j => j.elim0⟩
  | succ m ih =>
    obtain ⟨b,c,mc,t⟩ := ih
    let T := fun u : Fin n ⊕ J → X =>
      (∀ i, RowReady R a (u ∘ Sum.inr) i (u (.inl i))) ∧
      ∀ i j, ¬ R (a i) (u ∘ Sum.inr) (c i j)
    have ht : Over D M T := by
      apply over_and
      · apply over_all
        intro i
        apply over_and (fixed_row r (ha i) Sum.inr (.inl i))
        apply over_all
        intro k
        apply over_congr (over_not (over_and
          (over_iff_const (over_equal D M (.inl i) (.inl i)) (i < k))
          (fixed_row r (ha k) Sum.inr (.inl i))))
        intro u
        simp
      apply over_all
      intro i
      apply over_all
      intro j
      apply over_not
      exact over_fix (J := Fin n ⊕ J) r (Sum.elim (fun _ => .inl (.inl ()))
        (Sum.elim (fun p => .inl (.inr p)) (fun p => .inr (.inr p))))
        (a := WithOne (a i) (c i j)) (by rintro (_|p); exact mc i j; exact ha i p)
    choose w hw using g
    obtain ⟨u,hu,f,d⟩ := el _ T ht ⟨Sum.elim w y,hw,fun i j => both _ (ha i) _ (mc i j)⟩
    refine ⟨Fin.cons (u ∘ Sum.inr) b,fun i => Fin.cons (u (.inl i)) (c i),
      fun i => Fin.cases (hu _) (mc i),?_⟩
    intro i j
    cases j using Fin.cases with
    | zero => exact ⟨f i,fun l e => (Fin.not_lt_zero _ e).elim⟩
    | succ j =>
      refine ⟨(t i j).1,?_⟩
      intro l e
      cases l using Fin.cases with
      | zero => exact d i j
      | succ l => exact (t i j).2 l (Fin.succ_lt_succ_iff.mp e)

end SparseFO
