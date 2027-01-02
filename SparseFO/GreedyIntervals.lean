module
public import SparseFO.BallUpdates
public import SparseFO.BallOrdering

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X : Type} (q : X → Prop)

theorem prior_start (l : List X) (p : Prop) : Starts q p l ≤ Starts q False l := by
  cases l with
  | nil => exact le_rfl
  | cons u l =>
    rw [Starts,Starts]
    by_cases a : q u <;> by_cases b : p <;> simp [a,b]

theorem append_start (l r : List X) (p : Prop) :
    Starts q p (l++r) ≤ Starts q p l + Starts q False r := by
  induction l generalizing p with
  | nil => simpa [Starts] using prior_start q r p
  | cons u l ih =>
    rw [List.cons_append,Starts,Starts,add_assoc]
    exact Nat.add_le_add_left (ih _) _

theorem inverse_start (l : List X) (p : Prop) :
    Starts (fun u => ¬q u) (¬p) l ≤ Starts q p l + if p then 1 else 0 := by
  induction l generalizing p with
  | nil => simp [Starts]
  | cons u l ih =>
    rw [Starts,Starts]
    have := ih (q u)
    by_cases a : q u <;> by_cases b : p <;> simp [a,b] at * <;> omega

theorem inverted_runs (l : List X) :
    Starts (fun u => ¬q u) False l ≤ Starts q False l + 1 := by
  have t := inverse_start q l True
  rw [not_true_eq_false,ite_eq_left trivial] at t
  exact t.trans (Nat.add_le_add_right (prior_start q l True) _)

theorem opposite_runs (P : X → X → Bool) (x z : X) (l : List X) :
    Starts (fun y => SepBit P x z y) False l ≤ Starts (fun y => P y z) False l + 1 := by
  cases a : P x z with
  | true =>
    have eq : (fun y => SepBit P x z y = true) = (fun y => ¬P y z = true) := by
      funext y; cases b : P y z <;> simp [SepBit,a,b]
    rw [eq]
    exact inverted_runs _ _
  | false =>
    have eq : (fun y => SepBit P x z y = true) = (fun y => P y z = true) := by
      funext y; cases b : P y z <;> simp [SepBit,a,b]
    rw [eq]
    exact Nat.le_succ _

def BitRelation (P : X → X → Bool) := fun x y => P x y = true

theorem ball_update_work [Fintype X] {P : X → X → Bool} {c h : ℕ}
    (trace : TraceSlope (BitRelation P) c) (pc : 0 < c)
    {U V : Finset X} {l r : List X} (a : GreedyList (BitRelation P) U (fun _ => 1) l)
    (b : GreedyList (BitRelation P) V (fun _ => 1) r)
    (x : X) (w : X → ℕ) (zs : List X) (t : FeeTree X h) :
    (BallAdds P x w (l++r) zs t).2 ≤
      zs.length * ((2 * RunLimit c (BinaryLength (Fintype.card X)) + 1)*(1+4*h)) := by
  apply adds_visits
  intro z _
  refine (opposite_runs _ _ _ _).trans (Nat.add_le_add_right ?_ _)
  rw [two_mul]
  exact (append_start _ _ _ _).trans
    (Nat.add_le_add (greedy_runs trace pc a z) (greedy_runs trace pc b z))

end
end SparseFO
