module
public import SparseFO.HostPlan

@[expose] public section
open Function Finset
namespace SparseFO

noncomputable def innerSlack (c ε : ℝ) := min (ε/(3*(c+1))) 1

theorem inner_slack {c ε : ℝ} (h : 1 ≤ c) (p : 0 < ε) :
    0 < innerSlack c ε ∧
    ∀ b : ℝ, 1 ≤ b → b ≤ c → (1+innerSlack c ε)*(b+innerSlack c ε) ≤ b+ε := by
  have cp : 0 < c := lt_of_lt_of_le zero_lt_one h
  have d : 0 < innerSlack c ε := lt_min (by positivity) zero_lt_one
  refine ⟨d,?_⟩
  intro b _ e
  have t : innerSlack c ε ≤ 1 := min_le_right _ _
  have z : innerSlack c ε ≤ ε/(3*(c+1)) := min_le_left _ _
  rw [le_div_iff₀ (by positivity)] at z
  nlinarith [mul_le_mul_of_nonneg_right e d.le]

theorem host_substitution {C D n x y b δ ε : ℝ} (c : 0 ≤ C) (d : 0 ≤ D) (p : 0 < δ)
    (g : 1 ≤ b) (q : (1+δ)*(b+δ) ≤ b+ε) (a : 1 ≤ n) (r : 0 ≤ x)
    (v : x ≤ C * n^(1+δ)) (e : y ≤ D * x^(b+δ)) :
    y ≤ D * C^(b+δ) * n^(b+ε) := by
  have bp : 0 < b := lt_of_lt_of_le zero_lt_one g
  have nn := zero_le_one.trans a
  refine e.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow r v (by positivity)) d).trans ?_)
  rw [Real.mul_rpow c (by positivity),← Real.rpow_mul nn,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le a q) (by positivity)

end SparseFO
