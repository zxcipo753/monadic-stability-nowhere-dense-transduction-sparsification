module
public import SparseFO.DiscreteSlack

@[expose] public section
open Function Finset
namespace SparseFO

/-- The two arguments of a request are the excess arity and the
precision. A request concerns only the single level being expanded. -/
abbrev Prices := ℕ → ℕ → ℕ

def requestsFor : ℕ → ℕ → List (ℕ × ℕ)
  | 0,d => [(0,nextPrecision 2 d)]
  | k+1,d => (k+1,nextPrecision (k+3) d) :: requestsFor k (nextPrecision (k+3) d)

def readConstants (price : Prices) (k d : ℕ) :=
  (requestsFor k d).map fun i => (i.1+2,price i.1 i.2)

def foldConstants : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (b,C)::l => combineConstant b C (foldConstants l)

def coefficientFor (price : Prices) (k d : ℕ) :=
  foldConstants (readConstants price k d)

theorem request_count (k d : ℕ) : (requestsFor k d).length = k+1 := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih => rw [requestsFor,List.length_cons,ih]

theorem price_replay {p q : Prices} {k d : ℕ}
    (e : ∀ i ∈ requestsFor k d, p i.1 i.2 = q i.1 i.2) :
    coefficientFor p k d = coefficientFor q k d := by
  unfold coefficientFor readConstants
  apply congrArg foldConstants
  exact List.map_congr_left fun i h => congrArg (Prod.mk _) (e i h)

def CertifiedLevels (f : ℕ → ℕ → ℝ) (p : Prices) :=
  (∀ d, LocalEstimate (f 0) (fun _ => 0) 2 d (p 0 d)) ∧
  ∀ k d, LocalEstimate (f (k+1)) (f k) (k+3) d (p (k+1) d)

theorem constant_program {f : ℕ → ℕ → ℝ} {p : Prices} (h : CertifiedLevels f p) (k d n : ℕ) :
    f k n ≤ coefficientFor p k d * ((n:ℝ)+2)^(((k+3:ℕ):ℝ)+tolerance d) := by
  induction k generalizing n d with
  | zero =>
    have u := combine_constant (D := 0) (d := d) (by decide : 1 ≤ 2)
      (h.1 _) (by intro; simp) n
    change f 0 n ≤ (combineConstant 2 (p 0 (nextPrecision 2 d)) 0 : ℝ) * _
    rw [show ((0+3:ℕ):ℝ) = (↑(2:ℕ):ℝ)+1 by norm_num]
    exact u
  | succ k ih =>
    have u := combine_constant (D := coefficientFor p k (nextPrecision (k+3) d)) (d := d)
      (by omega : 1 ≤ k+3) (h.2 k _) (ih _) n
    rw [show ((k.succ+3:ℕ):ℝ) = ((k+3:ℕ):ℝ)+1 by push_cast; ring]
    exact u

theorem arbitrary_slack {f : ℕ → ℕ → ℝ} {p : Prices} (h : CertifiedLevels f p) (k d n : ℕ)
    {ε : ℝ} (e : tolerance d ≤ ε) :
    f k n ≤ coefficientFor p k d * ((n:ℝ)+2)^((k:ℝ)+3+ε) := by
  apply (constant_program h k d n).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  push_cast
  exact add_le_add_right e _

end SparseFO
