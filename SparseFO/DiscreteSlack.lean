module
public import SparseFO.ArityCosts

@[expose] public section
open Function Finset
namespace SparseFO

noncomputable def tolerance (d : ℕ) : ℝ := 1/((d:ℝ)+1)

def nextPrecision (b d : ℕ) := 3*(b+1)*(d+1)-1

theorem tolerance_range (d : ℕ) : 0 < tolerance d ∧ tolerance d ≤ 1 := by
  unfold tolerance
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by simp)⟩

theorem next_precision (b d : ℕ) :
    tolerance (nextPrecision b d) = innerSlack b (tolerance d) := by
  have u : nextPrecision b d + 1 = 3*(b+1)*(d+1) := Nat.sub_add_cancel (show 0 < 3*(b+1)*(d+1) by positivity)
  have t : (nextPrecision b d:ℝ) + 1 = 3*((b:ℝ)+1)*((d:ℝ)+1) := by exact_mod_cast u
  have z : tolerance d / (3*((b:ℝ)+1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(tolerance_range d).2,Nat.cast_nonneg (α := ℝ) b]
  rw [innerSlack,min_eq_left z,tolerance,t,tolerance,div_div,mul_comm ((d:ℝ)+1)]

def combineConstant (b C D : ℕ) := (C+1) + ((C+1)+D*(C+1)^(b+1))

def LocalEstimate (f g : ℕ → ℝ) (b d C : ℕ) :=
  ∀ n : ℕ, ∃ (size : Fin n → ℕ) (prep : ℝ) (work : Fin n → ℝ),
    f n ≤ prep + ∑ i, (work i + g (size i)) ∧
    prep ≤ ((C:ℝ)+1)*((n:ℝ)+2)^((b:ℝ)+tolerance d) ∧
    ∀ i, work i ≤ ((C:ℝ)+1)*((n:ℝ)+2)^((b:ℝ)+tolerance d) ∧
      (size i:ℝ)+2 ≤ ((C:ℝ)+1)*((n:ℝ)+2)^(1+tolerance d)

theorem combine_constant {f g : ℕ → ℝ} {b C D d : ℕ} (h : 1 ≤ b)
    (step : LocalEstimate f g b (nextPrecision b d) C)
    (child : ∀ n : ℕ, g n ≤ D*((n:ℝ)+2)^((b:ℝ)+tolerance (nextPrecision b d))) (n : ℕ) :
    f n ≤ combineConstant b C D*((n:ℝ)+2)^((b:ℝ)+1+tolerance d) := by
  let δ := tolerance (nextPrecision b d)
  have one : 1 ≤ (b:ℝ) := by exact_mod_cast h
  have p : 0 < δ := (tolerance_range _).1
  have z : (1+δ)*((b:ℝ)+δ) ≤ b+tolerance d := by
    unfold δ
    rw [next_precision]
    exact (inner_slack one (tolerance_range d).1).2 _ one le_rfl
  have small : δ ≤ tolerance d := by nlinarith
  obtain ⟨s,a,w,price,start,node⟩ := step n
  have v : 1 ≤ (n:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have pos : 0 ≤ (C:ℝ)+1 := by positivity
  have grow := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le v
    (add_le_add_right small (b:ℝ))) pos
  have j : ((C:ℝ)+1)^((b:ℝ)+δ) ≤ ((C:ℝ)+1)^(b+1) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by simp)
    rw [Nat.cast_add_one]
    exact add_le_add_right (tolerance_range _).2 _
  simp only [combineConstant,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow]
  rw [show (b:ℝ)+1+tolerance d = b+tolerance d+1 by ring]
  apply price.trans
  refine charge_prefixes pos (by positivity) (start.trans grow) ?_
  intro i
  rw [add_mul]
  apply add_le_add ((node i).1.trans grow)
  apply (host_substitution pos (Nat.cast_nonneg D) p one z v (by positivity)
    (node i).2 (child (s i))).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left j (by positivity)) (by positivity)

end SparseFO
