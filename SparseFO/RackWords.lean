module
public import SparseFO.RackCertificate
public import SparseFO.DiscreteSlack

@[expose] public section
open Function Finset
namespace SparseFO

/-- An indexed pass with up to a fixed power of the address length
charged per visit. The input and the whole work area fit in the range. -/
def wordVisits (q m t : ℕ) := (m+t+1) * (BinaryLength (m+t))^q

def wordScale (q d : ℕ) := 2*(q+1)*(d+1)+1

def wordCoefficient (q d C : ℕ) := wordScale q d ^ q * (C+1)^2

theorem binary_scale (q d n : ℕ) :
    (BinaryLength n : ℝ)^q ≤ (wordScale q d:ℝ)^q * ((n:ℝ)+1)^(tolerance d) := by
  let δ := tolerance d / ((q:ℝ)+1)
  have p : 0 < δ := div_pos (tolerance_range d).1 (by positivity)
  have L : (1:ℝ)/2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have h : 1/(δ*Real.log 2) + 1 ≤ wordScale q d := by
    have z : 0 < Real.log 2 := by linarith
    simp only [wordScale,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    apply add_le_add_left
    rw [div_le_iff₀ (by positivity)]
    calc
      1 ≤ 2 * Real.log 2 := by linarith
      _ = _ := by unfold δ tolerance; field_simp
  have b := pow_le_pow_left₀ (by positivity) ((length_bound p n).trans
    (mul_le_mul_of_nonneg_right h (by positivity))) q
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity)] at b
  apply b.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (by simp)
  have e : ((q:ℝ)+1)*δ = tolerance d := by unfold δ; field_simp
  linarith

theorem word_scale {q m t d : ℕ} :
    (wordVisits q m t:ℝ) ≤ (wordScale q d:ℝ)^q * ((m:ℝ)+t+1)^(1+tolerance d) := by
  have h := binary_scale q d (m+t)
  rw [Nat.cast_add] at h
  rw [wordVisits,Nat.cast_mul,Nat.cast_pow,Nat.cast_add_one,Nat.cast_add,
    Real.rpow_add (by positivity),Real.rpow_one,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem charge_words (q : ℕ) {m t d C : ℕ} {x b : ℝ}
    (base : (m:ℝ)+1 ≤ x) (one : 1 ≤ b)
    (h : (t:ℝ) ≤ C*x^(b+tolerance d)) :
    (wordVisits q m t:ℝ) ≤ wordCoefficient q d C * x^((1+tolerance d)*(b+tolerance d)) := by
  have big := (show (1:ℝ) ≤ (m:ℝ)+1 by simp).trans base
  have p := (tolerance_range d).1
  have hx : 0 < x := zero_lt_one.trans_le big
  have a : (m:ℝ)+t+1 ≤ ((C:ℝ)+1)*x^(b+tolerance d) := by
    rw [add_mul,one_mul]
    linarith [base.trans (Real.self_le_rpow_of_one_le big (by linarith : 1 ≤ b+tolerance d))]
  have sq : ((C:ℝ)+1)^(1+tolerance d) ≤ ((C:ℝ)+1)^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by simp) (by linarith [(tolerance_range d).2])
  apply (word_scale (q := q) (m := m) (t := t) (d := d)).trans
  simp only [wordCoefficient,Nat.cast_mul,Nat.cast_pow,Nat.cast_add_one]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (Real.rpow_le_rpow (by positivity) a (by positivity : 0 ≤ 1+tolerance d)).trans
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul (by positivity),
    mul_comm (b+tolerance d)]
  exact mul_le_mul_of_nonneg_right sq (by positivity)

end SparseFO
