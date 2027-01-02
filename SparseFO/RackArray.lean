module
public import SparseFO.RackScanPrice

@[expose] public section
open Function Finset
namespace SparseFO

variable (b : ℕ → ℕ) (d : ℕ) {P : Type} {n k : ℕ} {E : Fin n → Fin n → Prop}

def scaleCap (Q : ℕ) (rate : ℕ → ℕ) :=
  ∑ j ∈ range (volumeDepthCap b (Radius Q)+1), rate j

theorem scale_cap (s : Simple E) (mem : BudgetGraph b E) (Q : ℕ) (rate : ℕ → ℕ) :
    rate (graphDepth Q s) ≤ scaleCap b Q rate := by
  let h := volumeDepthCap b (Radius Q)
  have z : graphDepth Q s ≤ h := rank_limit s _ fun i v => by
    rw [zero_add]; exact (run_ceiling s (mem (3*Radius Q)) v).le
  exact single_le_sum (f := rate) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (Nat.lt_succ_of_le z))

def arrayPrice (p : GraphQuestion P k) (d : ℕ) :=
  let g := emitQuestion p
  scaleCap b g.1 (fun j => scanQuote (g.2 j)) * (volumePrice b (Radius g.1) d + 1)

theorem volume_base (s : Simple E) (mem : BudgetGraph b E) (Q : ℕ) :
    let W := rankVolume s (Radius Q) n (FreshRun E (3*Radius Q) univ)
    (W 0:ℝ)+1 ≤ ((volumePrice b (Radius Q) d:ℝ)+1) * ((n:ℝ)+1)^(1+tolerance d) := by
  intro W
  have u := volume_price b (Radius Q) d s mem
    (rank_size (rank_volume s (FreshRun E (3*Radius Q) univ) n (by simp))) 0
  rw [Fintype.card_fin,Nat.cast_zero,zero_add] at u
  have p := (tolerance_range d).1
  rw [add_mul,one_mul]
  exact add_le_add u (Real.one_le_rpow (by simp) (by positivity))

theorem array_price (s : Simple E) (mem : BudgetGraph b E) (p : GraphQuestion P k) :
    (arrayWork (fromRecipes (emitQuestion p).2 n E s) n:ℝ) ≤
      arrayPrice b p d*((n:ℝ)+1)^(1+tolerance d) := by
  let g := emitQuestion p
  let Q := g.1
  let H := FreshRun E (3*Radius Q) univ
  let W := rankVolume s (Radius Q) n H
  let price := fun j => scanQuote (g.2 j)
  have y := scan_quote s (g.2 (rankDepth s H)) H (rank_volume s H n (by simp))
  rw [card_univ,Fintype.card_fin] at y
  have u := y.trans (Nat.mul_le_mul_right _ (scale_cap b s mem Q price))
  have v : (arrayWork (fromRecipes (emitQuestion p).2 n E s) n:ℝ) ≤
      scaleCap b Q price * ((W 0:ℝ)+1) := by
    rw [← Nat.cast_add_one,← Nat.cast_mul]
    exact Nat.cast_le.mpr u
  apply v.trans
  simp only [arrayPrice,Nat.cast_mul,Nat.cast_add_one]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (volume_base b d s mem Q) (by positivity)

def panelPrice (p : GraphQuestion P k) (d : ℕ) := 4*(arrayPrice b p d+1)

theorem panel_price (s : Simple E) (mem : BudgetGraph b E) (p : GraphQuestion P k)
    (small : k ≤ 1) :
    (panelMass (questionPanel p s):ℝ) ≤ panelPrice b p d * ((n:ℝ)+1)^(1+tolerance d) := by
  obtain ⟨_,_,u⟩ := synthesized_answers p small
  apply (Nat.cast_le (α := ℝ) |>.mpr (output_mass p (u n E s).1)).trans
  rw [panelPrice]
  push_cast
  rw [mul_assoc,add_mul,one_mul,add_assoc _ (n:ℝ) 1]
  exact mul_le_mul_of_nonneg_left (add_le_add (array_price b d s mem p)
    (Real.self_le_rpow_of_one_le (by simp) (by linarith [(tolerance_range d).1]))) (by positivity)

end SparseFO
