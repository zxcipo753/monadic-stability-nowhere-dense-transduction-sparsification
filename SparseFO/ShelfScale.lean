module
public import SparseFO.InstalledPrefix

@[expose] public section
open Function Finset
namespace SparseFO


variable {A B C δ : ℝ} {v m q : ℕ}

theorem shelf_scale (a : 0 ≤ A) (b : 0 ≤ B) (p : 0 < δ)
    (count : (q:ℝ) ≤ C*((↑(m+1:ℕ):ℝ)+2)^(1+δ))
    (h : (v:ℝ) ≤ A*(1+(m:ℝ))^(2+δ) + A*(1+(m:ℝ))^(2+δ) + q * (B*(1+(m:ℝ))^(1+δ))) :
    (v:ℝ) ≤ (A+A+C*B)*((↑(m+1:ℕ):ℝ)+2)^(2+(δ+δ)) := by
  have le : 1+(m:ℝ) ≤ (↑(m+1:ℕ):ℝ)+2 := by push_cast; linarith
  have z := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) le (by positivity : 0 ≤ (2:ℝ)+δ)) a
  apply combine_prefix_price (add_nonneg a a) b p count
  rw [add_mul A A]
  exact h.trans (add_le_add (add_le_add z z) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) le (by positivity)) b)
    (by positivity)))

end SparseFO
