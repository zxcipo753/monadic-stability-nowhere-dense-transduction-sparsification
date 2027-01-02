module
public import SparseFO.RackTraces

@[expose] public section
open Function Finset
namespace SparseFO

open scoped Classical

def finer (m d : ℕ) := (m+1)*(d+1)-1

theorem finer_rate (m d : ℕ) : tolerance (finer m d) = tolerance d / ((m:ℝ)+1) := by
  have n : (finer m d:ℝ)+1 = ((m:ℝ)+1)*((d:ℝ)+1) := by
    exact_mod_cast Nat.sub_add_cancel (show 0 < (m+1)*(d+1) by positivity)
  rw [tolerance,n,tolerance,div_div,mul_comm]

theorem half_rate (d : ℕ) : tolerance (finer 1 d) = tolerance d / 2 := by
  rw [finer_rate]; norm_num

def logPrice (d : ℕ) := 2*(d+1)+1

theorem log_price (d : ℕ) :
    1/(tolerance d * Real.log 2) + 1 ≤ (logPrice d:ℝ) := by
  have L : (1:ℝ)/2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have z : 0 < Real.log 2 := by linarith
  have p := (tolerance_range d).1
  simp only [logPrice,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  apply add_le_add_left
  rw [div_le_iff₀ (by positivity)]
  calc
    1 ≤ 2 * Real.log 2 := by linarith
    _ = _ := by unfold tolerance; field_simp

variable (b : ℕ → ℕ) (r d : ℕ) {X : Type} [Fintype X] {G : X → X → Prop}

def BudgetGraph (b : ℕ → ℕ) (G : X → X → Prop) := ∀ r, ¬ CliqueMinor G r (b r)

omit [Fintype X] in
theorem budget_subgraph {Y : Type} {E : Y → Y → Prop} (h : BudgetGraph b G)
    (f : Y → X) (inj : Injective f) (keep : ∀ x y, E x y → G (f x) (f y)) :
    BudgetGraph b E := fun j bad => h j (minor_push inj keep bad)

def crossingPrice (r d : ℕ) :=
  let j := finer 2 d
  14*(ballPrice b r j+2)*(logPrice j)^2

theorem crossing_price (s : Simple G) (h : BudgetGraph b G) (U : Finset X) (l : List X)
    (g : GreedyList (ClosedBall G r) U (fun _ => 1) l) (z : X) :
    (Starts (fun x => ClosedBall G r x z) False l : ℝ) ≤
      crossingPrice b r d * ((Fintype.card X:ℝ)+1)^tolerance d := by
  let j := finer 2 d
  have p := (tolerance_range j).1
  have nn := Nat.cast_nonneg (α := ℝ) (ballPrice b r j)
  have t := greedy_runs (ball_slope nn p (ball_price b r j G s h)) (Nat.succ_pos _) g z
  have a := run_bound p nn (Fintype.card X)
  have e : tolerance j + tolerance j + tolerance j = tolerance d := by
    rw [show tolerance j = _ from finer_rate 2 d]; norm_num; ring
  rw [e] at a
  apply (le_trans (Nat.cast_le.mpr t) a).trans
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [crossingPrice,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (log_price j) _) (by positivity)) (by positivity)

def slopePrice (r d : ℕ) := 2 * crossingPrice b r d

theorem load_price (s : Simple G) (h : BudgetGraph b G)
    {l : List X} {B : List (List X)}
    (g : GreedyList (ClosedBall G r) univ (fun _ => 1) l) (u : BallBlocks G r l B) (z : X) :
    (BlockLoadAt G r B z:ℝ) ≤ slopePrice b r d * ((Fintype.card X:ℝ)+1)^tolerance d := by
  have a := (Nat.le_add_right _ _).trans (overlap_bit s u z)
  rw [slopePrice,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  exact le_trans (by exact_mod_cast a)
    (mul_le_mul_of_nonneg_left (crossing_price b r d s h _ _ g z) (by norm_num))

theorem slope_price (s : Simple G) (h : BudgetGraph b G) :
    VolumeSlope G r (slopePrice b r d*((Fintype.card X:ℝ)+1)^tolerance d) := by
  intro S A
  have u : BudgetGraph b (InducedEdge G S) :=
    budget_subgraph b h Subtype.val Subtype.val_injective (fun _ _ e => e)
  have e : Simple (InducedEdge G S) :=
    ⟨fun _ => s.1 _, fun _ _ => s.2 _ _⟩
  have t := load_price b r d e u A.order A.cut
  have size : (Fintype.card ↥S : ℝ) ≤ (Fintype.card X : ℝ) := by
    rw [Fintype.card_coe]
    exact_mod_cast card_le_univ S
  rw [← Nat.cast_sum,piece_sum,Nat.cast_sum]
  refine le_trans (sum_le_sum (fun z _ => (t z).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (add_le_add_left size 1)
      (tolerance_range d).1.le) (by positivity)))) ?_
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_coe]

end SparseFO
