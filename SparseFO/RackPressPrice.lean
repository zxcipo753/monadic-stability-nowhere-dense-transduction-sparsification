module
public import SparseFO.RackWidths

@[expose] public section
open Function Finset
namespace SparseFO

variable (b : ℕ → ℕ) (d : ℕ) {P : Type} {n k m : ℕ} {E : Fin n → Fin n → Prop} {g : BitStore}

def cellsPrice (p : GraphQuestion P k) (d : ℕ) :=
  72 * widePrice d (workPrice b p (finer 1 d)) +
    (scaleCap b (emitQuestion p).1 (pressFee p)+1)*(8*panelPrice b p d)

theorem cells_price (p : GraphQuestion P k) (small : k ≤ 1) (s : Simple E)
    (mem : BudgetGraph b E) (e : ShowsGraph g E) (c : CodeOrders n g p) :
    (preparationCells (pressRate p) s g p c:ℝ) ≤ cellsPrice b p d*((n:ℝ)+1)^(2+tolerance d) := by
  have h := scale_cap b s mem (emitQuestion p).1 (pressFee p)
  rw [press_fee] at h
  simp only [preparationCells,cellsPrice,press_fee,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_one]
  rw [add_mul]
  apply add_le_add
  · have t := (read_traffic e s p).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      ((material_cost _ _ _).trans (allocation_steps _ _ _))))
    have z := Nat.cast_le (α := ℝ) |>.mpr t
    rw [Nat.cast_mul,Nat.cast_ofNat] at z
    rw [mul_assoc]
    exact z.trans (mul_le_mul_of_nonneg_left
      (wide_price _ _ _ _ (work_price b (finer 1 d) p small s mem)) (by positivity))
  have z := Nat.cast_le (α := ℝ) |>.mpr (build_traffic e s (pressRate p) p c)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at z
  apply z.trans
  rw [mul_assoc]
  apply mul_le_mul (by exact_mod_cast Nat.add_le_add_right h 1) _ (by positivity) (by positivity)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (panel_price b d s mem p small)
    (by positivity : (0:ℝ) ≤ 8)) (by positivity : 0 ≤ (n:ℝ)+1)).trans
  conv => rhs; rw [show (2:ℝ)+tolerance d = 1+(1+tolerance d) by ring,
    Real.rpow_add (by positivity),Real.rpow_one]
  exact le_of_eq (by ring)

def pressPrice (p : GraphQuestion P k) (d : ℕ) :=
  32 * widePrice d (48 * cellsPrice b p (finer 1 d))

theorem press_price (f : P ≃ Fin m) (p : GraphQuestion P k) (small : k ≤ 1)
    (s : Simple E) (mem : BudgetGraph b E) (e : ShowsGraph g E) (j : SheetOrder n g p) :
    (pressTime n g f p j:ℝ) ≤ pressPrice b p d*((n:ℝ)+1)^(2+tolerance d) := by
  obtain ⟨c,_,bound⟩ := press_cells e f p j
  have le : pressCells n g f p j ≤ 48 * preparationCells (pressRate p) s g p c := by
    have := setup_cells e s (pressRate p) f p c
    omega
  have v := Nat.cast_le (α := ℝ) |>.mpr le
  rw [Nat.cast_mul,Nat.cast_ofNat] at v
  have u := v.trans (mul_le_mul_of_nonneg_left (cells_price b (finer 1 d) p small s mem e c)
    (by positivity))
  rw [← mul_assoc,← Nat.cast_ofNat (R := ℝ) (n := 48),← Nat.cast_mul] at u
  rw [pressTime,Nat.mul_assoc,pressPrice,Nat.cast_mul,Nat.cast_ofNat]
  conv => rhs; rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  exact mul_le_mul_of_nonneg_left (wide_price _ _ _ _ u) (by positivity)

end SparseFO
