module
public import SparseFO.RowAnswers

@[expose] public section
open Function Finset
namespace SparseFO


variable (a : ℕ → ℕ → Bool × ℕ)

/-- A depth-first walk uses an accumulator. A hit allocates one cell
and a failed test returns immediately. No list concatenation is executed. -/
inductive WindowExecution : ℕ → ℕ → List ℕ → ℕ → List ℕ → Prop where
  | hit {l s} (h : (a l (l+1)).1 = true) :
      WindowExecution 0 l s (1+(a l (l+1)).2) (l::s)
  | miss {l s} (h : (a l (l+1)).1 = false) :
      WindowExecution 0 l s (1+(a l (l+1)).2) s
  | prune {j l s} (h : (a l (l+2^(j+1))).1 = false) :
      WindowExecution (j+1) l s (1+(a l (l+2^(j+1))).2) s
  | split {j l s t u v w} (h : (a l (l+2^(j+1))).1 = true)
      (r : WindowExecution j (l+2^j) s t u) (q : WindowExecution j l u v w) :
      WindowExecution (j+1) l s (1+(a l (l+2^(j+1))).2+v+t) w

def windowPay (a : ℕ → ℕ → Bool × ℕ) (l r : ℕ) :=
  ((a l r).1,1+(a l r).2)

theorem pay_window (j l : ℕ) :
    (windowRun (windowPay a) j l).1 = (windowRun a j l).1 := by
  induction j generalizing l with
  | zero => rfl
  | succ j ih =>
    by_cases h : (a l (l+2^(j+1))).1 = true <;> simp [windowRun,windowPay,ih,h]

theorem window_execution (j l : ℕ) (s : List ℕ) :
    WindowExecution a j l s (windowRun (windowPay a) j l).2
      ((windowRun (windowPay a) j l).1 ++ s) := by
  induction j generalizing l s with
  | zero =>
    rw [windowRun]
    by_cases h : (a l (l+1)).1 = true
    · simpa [windowPay,h] using (WindowExecution.hit (s := s) (a := a) h)
    simpa [windowPay,h] using (WindowExecution.miss (s := s) (a := a) (Bool.eq_false_iff.mpr h))
  | succ j ih =>
    rw [windowRun]
    by_cases h : (a l (l+2^(j+1))).1 = true
    · rw [ite_eq_left (show (windowPay a l (l+2^(j+1))).1 = true from h)]
      simp only [List.append_assoc]
      exact .split h (ih _ _) (ih _ _)
    rw [ite_eq_right (show (windowPay a l (l+2^(j+1))).1 ≠ true from h)]
    exact .prune (Bool.eq_false_iff.mpr h)

theorem window_unique {j l s d t} (r : WindowExecution a j l s d t) :
    d = (windowRun (windowPay a) j l).2 ∧ t = (windowRun (windowPay a) j l).1 ++ s := by
  induction r with
  | hit h | miss h | prune h => simp [windowRun,windowPay,h]
  | split h _ _ u v =>
    simp [windowRun,windowPay,h,u.1,u.2,v.1,v.2,List.append_assoc]

end SparseFO
