module
public import SparseFO.RackCrossing

@[expose] public section
open Function Finset
namespace SparseFO

variable (b : ℕ → ℕ) (r d : ℕ) {X : Type} [Fintype X] {G : X → X → Prop}

def volumeDepthCap (r : ℕ) := runCeiling (3*r) (b (3*r))

def volumePrice (r d : ℕ) :=
  let h := volumeDepthCap b r
  (1+2*slopePrice b r (finer h d))^h

theorem volume_price (s : Simple G) (m : BudgetGraph b G) {W : ℕ → ℕ}
    (tree : VolumeTree s r (FreshRun G (3*r) univ) W) (p : ℕ) :
    (W p : ℝ) ≤ volumePrice b r d * ((Fintype.card X : ℝ)+1)^((p:ℝ)+1+tolerance d) := by
  let h := volumeDepthCap b r
  let C : ℝ := slopePrice b r (finer h d)
  have nn : 0 ≤ C := Nat.cast_nonneg _
  have pos := (tolerance_range d).1
  have lim (n : ℕ) (t : DeletionRun G (3*r) n) : n < h := run_ceiling s (m _) t
  have u := volume_depth (slope_price b r (finer h d) s m) (by positivity) lim tree p
  rw [Nat.sub_zero,card_univ,← pow_succ',finer_rate] at u
  let x : ℝ := (Fintype.card X : ℝ)+1
  have a : 1 ≤ x := by unfold x; simp
  have v : (Fintype.card X : ℝ)^(p+1) ≤ x^(p+1) :=
    pow_le_pow_left₀ (by positivity) (by unfold x; linarith) _
  refine u.trans (le_trans (mul_le_mul v (iterated_slope nn pos a h)
    (by positivity) (pow_nonneg (by linarith) _)) ?_)
  have z : (volumePrice b r d:ℝ) = (1+2*C)^h := by
    simp only [volumePrice,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
    rfl
  rw [z]
  change x^(p+1)*((1+2*C)^h*x^tolerance d) ≤ (1+2*C)^h*x^((p:ℝ)+1+tolerance d)
  rw [Real.rpow_add (by linarith),← Nat.cast_add_one,Real.rpow_natCast]
  exact le_of_eq (by ring)

def entryPrice (d : ℕ) := 2*densityPrice d (b (2^densityRounds d))+1

variable {n : ℕ} {E : Fin n → Fin n → Prop} {A : AdjLists n}

theorem entry_price (s : Simple E) (mem : BudgetGraph b E) (h : ListsFor E A) :
    (allEntries A : ℝ) ≤ entryPrice b d * ((n:ℝ)+1)^(1+tolerance d) := by
  have p := (tolerance_range d).1
  have t := density_price d s (mem _) univ
  rw [card_univ,Fintype.card_fin] at t
  have u : (1:ℝ) ≤ ((n:ℝ)+1)^(1+tolerance d) := Real.one_le_rpow (by simp) (by positivity)
  have z : allEntries A ≤ 2*EdgeNumber E univ+1 := by
    rw [listed_entries s h,EdgeNumber]
    omega
  have a : (allEntries A : ℝ) ≤ 2*(EdgeNumber E univ : ℝ)+1 := by exact_mod_cast z
  rw [entryPrice,Nat.cast_add_one,Nat.cast_mul,Nat.cast_ofNat,add_mul,one_mul,mul_assoc]
  linarith [Nat.cast_nonneg (α := ℝ) n]

def distancePrice (r d : ℕ) := 1+r*(2+entryPrice b d)

theorem distance_price (s : Simple E) (mem : BudgetGraph b E) (h : ListsFor E A) :
    (tableAccess A r : ℝ) ≤ distancePrice b r d * ((n:ℝ)+1)^(2+tolerance d) := by
  have p := (tolerance_range d).1
  let t := (n:ℝ)+1
  let C : ℝ := entryPrice b d
  have a : (n:ℝ) ≤ t^(1+tolerance d) :=
    (show (n:ℝ) ≤ t by unfold t; linarith).trans
      (Real.self_le_rpow_of_one_le (by unfold t; simp) (by linarith))
  have f : (rowAccess A r : ℝ) ≤ (1+(r:ℝ)*(2+C))*t^(1+tolerance d) := by
    have w : (allEntries A : ℝ) ≤ C*t^(1+tolerance d) := entry_price b d s mem h
    simp only [rowAccess,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    nlinarith [mul_le_mul_of_nonneg_left (show 2*(n:ℝ)+allEntries A ≤
      (2+C)*t^(1+tolerance d) by linarith) (Nat.cast_nonneg r)]
  rw [tableAccess,Nat.cast_mul,show (2:ℝ)+tolerance d = 1+(1+tolerance d) by ring,
    Real.rpow_add (by positivity),Real.rpow_one,mul_left_comm (↑(distancePrice b r d):ℝ)]
  simp only [distancePrice,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.cast_mul]
  exact mul_le_mul (le_add_of_nonneg_right zero_le_one) f (by positivity) (by positivity)

end SparseFO
