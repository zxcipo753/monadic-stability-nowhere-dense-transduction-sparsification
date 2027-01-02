module
public import SparseFO.RackWorkPrice

@[expose] public section
open Function Finset
namespace SparseFO

def widthPrice (d C : ℕ) := logPrice (finer 2 d)*(5*C+2)

theorem width_price (d C n v : ℕ)
    (h : (v:ℝ) ≤ C*((n:ℝ)+1)^(2+tolerance d)) :
    (BinaryLength (5*v+n+1):ℝ) ≤ widthPrice d C*((n:ℝ)+1)^tolerance d := by
  let δ := tolerance d
  let u := tolerance (finer 2 d)
  have pos : 0 < u := (tolerance_range _).1
  have a := (tolerance_range d).1
  let x := (n:ℝ)+1
  have one : 1 ≤ x := by simp [x]
  have z : 0 < x := by linarith
  have l : x ≤ x^(2+δ) := Real.self_le_rpow_of_one_le one (by unfold δ; linarith)
  have e : (↑(5*v+n+1:ℕ):ℝ)+1 ≤ (5*(C:ℝ)+2)*x^(2+δ) := by
    push_cast
    change (v:ℝ) ≤ C*x^(2+δ) at h
    rw [add_mul,mul_assoc]
    linarith [show x = (n:ℝ)+1 from rfl]
  have y : (2+δ)*u ≤ δ := by
    unfold u
    rw [finer_rate]
    norm_num
    unfold δ
    nlinarith [(tolerance_range d).2]
  apply (length_bound pos (5*v+n+1)).trans
  apply (mul_le_mul (log_price _) (Real.rpow_le_rpow (by positivity) e pos.le)
    (by positivity) (by positivity)).trans
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul z.le,← mul_assoc,widthPrice]
  push_cast
  apply mul_le_mul _ (Real.rpow_le_rpow_of_exponent_le one y) (by positivity) (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.rpow_le_self_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) C])
    (tolerance_range _).2

def widePrice (d C : ℕ) := C * widthPrice (finer 1 d) C

theorem wide_price (d C n v : ℕ)
    (h : (v:ℝ) ≤ C*((n:ℝ)+1)^(2+tolerance (finer 1 d))) :
    (↑(v*BinaryLength (5*v+n+1):ℕ):ℝ) ≤ widePrice d C*((n:ℝ)+1)^(2+tolerance d) := by
  rw [Nat.cast_mul]
  apply (mul_le_mul h (width_price _ _ _ _ h) (by positivity) (by positivity)).trans
  rw [mul_mul_mul_comm,← Real.rpow_add (by positivity),half_rate,
    show (2:ℝ)+tolerance d/2+tolerance d/2 = 2+tolerance d by ring,widePrice,Nat.cast_mul]

end SparseFO
