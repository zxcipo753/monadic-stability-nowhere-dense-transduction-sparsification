module
public import SparseFO.IntervalCharge
public import SparseFO.CrossingBound

@[expose] public section
open Function Finset
namespace SparseFO

theorem tuple_height (t d m : ℕ) :
    probeHeight (t*m^d)+1 ≤ (t+d+2)*probeHeight m := by
  have a : m+1 < 2^probeHeight m := Nat.lt_pow_succ_log_self (by decide) _
  have b : t*m^d < 2^(t+probeHeight m*d) := by
    rw [pow_add,pow_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (show m ≤ 2^probeHeight m by omega) _))
      (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity))
  have e : t*m^d+1 < 2^(t+probeHeight m*d+1) := by rw [pow_succ]; omega
  have g := Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _) e
  have u : 1 ≤ probeHeight m := Nat.le_add_left _ _
  change Nat.log 2 (t*m^d+1)+1+1 ≤ _
  nlinarith [Nat.mul_le_mul_left t u]

variable {L : ℕ → Type} (G : SchemeData L) [SchemeWiring G]
    [Fintype (L 0)] (c : SymbolIndex L)

def queryWidth (i : ℕ) := queryFactor G i *
  (Fintype.card G.tags+Fintype.card G.slots+2)

theorem width_bound {m : ℕ} (s : InputTape m) (x : Fin m) (i : ℕ) :
    queryCount G c s x i ≤ queryWidth G i * probeHeight m *
      (portCount G c s x + portEdges G c s x + 1) := by
  apply (query_count G c s x i).trans
  unfold queryWidth
  rw [mul_assoc (queryFactor G i) _ (probeHeight m)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (tuple_height _ _ _))

theorem query_growth {δ C : ℝ} (p : 0 < δ) {j m v e q : ℕ}
    (b : q ≤ j*probeHeight m*(v+e+1))
    (g : (v:ℝ)+e ≤ C*((m:ℝ)+2)^(1+δ)) :
    (q:ℝ) ≤ j*(1/(δ*Real.log 2)+1)*(C+1)*((m:ℝ)+2)^(1+(δ+δ)) := by
  have hl : (probeHeight m:ℝ) ≤ (1/(δ*Real.log 2)+1)*((m:ℝ)+2)^δ := by
    have two : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact (length_bound p m).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by linarith) p.le) (by positivity))
  have hv : (v:ℝ)+e+1 ≤ (C+1)*((m:ℝ)+2)^(1+δ) := by
    rw [add_mul,one_mul]
    exact add_le_add g (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity))
  have r : (q:ℝ) ≤ j*(probeHeight m:ℝ)*(v+e+1:ℝ) := by exact_mod_cast b
  apply r.trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg j)) hv
    (by positivity) (by positivity)).trans
  rw [show (1:ℝ)+(δ+δ) = δ+(1+δ) by ring,Real.rpow_add (by positivity) δ (1+δ)]
  exact le_of_eq (by ring)

end SparseFO
