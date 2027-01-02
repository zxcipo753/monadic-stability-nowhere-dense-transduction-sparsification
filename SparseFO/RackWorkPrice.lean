module
public import SparseFO.RackOrderFee

@[expose] public section
open Function Finset
namespace SparseFO

variable (b : ℕ → ℕ) (d : ℕ) {P : Type} {n k : ℕ} {E : Fin n → Fin n → Prop}

def workFactor (p : GraphQuestion P k) (j : ℕ) :=
  let g := emitQuestion p
  (20 + 0 + countRecipe (g.2 j) + (j+1)*(3*Radius g.1+2))^6

theorem work_factor (p : GraphQuestion P k) :
    workFactor p = compilerScale p (fun _ => 0) := by
  funext j
  simp only [workFactor,compilerScale,count_recipe]

def workPrice (p : GraphQuestion P k) (d : ℕ) :=
  let Q := (emitQuestion p).1
  let D := arrayPrice b p d
  scaleCap b Q (workFactor p) *
    (preprocessPrice b (Radius Q) d + (volumePrice b (Radius Q) d + 1) + (9*D+1) + D + 1)

theorem directory_price (s : Simple E) (mem : BudgetGraph b E) (Q : ℕ) :
    (directories Q s:ℝ) ≤ ((volumePrice b (Radius Q) d:ℝ)+1)*((n:ℝ)+1)^(2+tolerance d) := by
  have a := volume_base b d s mem Q
  unfold directories
  dsimp only
  push_cast
  apply (mul_le_mul_of_nonneg_left a (show 0 ≤ (n:ℝ)+1 by positivity)).trans
  rw [show (2:ℝ)+tolerance d = 1+(1+tolerance d) by ring,Real.rpow_add (by positivity)
    1 (1+tolerance d),Real.rpow_one]
  exact le_of_eq (by ring)

theorem work_price (p : GraphQuestion P k) (small : k ≤ 1) (s : Simple E)
    (mem : BudgetGraph b E) :
    (prepareCharge p (fun _ => 0) s:ℝ) ≤ workPrice b p d * ((n:ℝ)+1)^(2+tolerance d) := by
  let Q := (emitQuestion p).1
  let g := fromRecipes (emitQuestion p).2
  let D : ℝ := arrayPrice b p d
  let δ := tolerance d
  have pos : 0 < δ := (tolerance_range d).1
  obtain ⟨_,_,h⟩ := synthesized_answers p small
  let H := FreshRun E (3*Radius Q) univ
  have j := rank_meter (rank_volume s H n (by simp))
  have f := (h n E s).1
  have u := array_price b d s mem p
  have len : (n:ℝ)+1 ≤ ((n:ℝ)+1)^(1+δ) := Real.self_le_rpow_of_one_le (by simp) (by linarith)
  have big : ((n:ℝ)+1)^(1+δ) ≤ ((n:ℝ)+1)^(2+δ) :=
    Real.rpow_le_rpow_of_exponent_le (by simp) (by linarith)
  have ext : ((n:ℝ)+1)*(arrayWork (g n E s) n:ℝ) ≤ D*((n:ℝ)+1)^(2+δ) := by
    apply (mul_le_mul_of_nonneg_left u (show 0 ≤ (n:ℝ)+1 by positivity)).trans
    rw [show (2:ℝ)+δ = 1+(1+δ) by ring,Real.rpow_add (by positivity) 1 (1+δ),Real.rpow_one]
    exact le_of_eq (by ring)
  have step := Nat.cast_le (α := ℝ) |>.mpr (scale_cap b s mem Q (workFactor p))
  rw [work_factor] at step
  simp only [prepareCharge,workPrice,work_factor,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  rw [mul_assoc]
  apply mul_le_mul step _ (by positivity) (by positivity)
  conv => rhs; rw [add_mul,one_mul,add_mul,add_mul,add_mul]
  rw [add_assoc _ (n:ℝ) 1]
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (preprocess_price b _ d s mem j) (directory_price b d s mem Q))
    (build_space pos p f u)) ext) (len.trans big)

end SparseFO
