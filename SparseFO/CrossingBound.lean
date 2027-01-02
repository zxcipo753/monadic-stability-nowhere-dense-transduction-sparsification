module
public import SparseFO.DoublingPotential

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

def BinaryLength (n : ℕ) := Nat.log 2 (n+1) + 1

def RunLimit (c t : ℕ) := 1 + t + t*FeeFactor c (2*t)

theorem length_bound {δ : ℝ} (pos : 0 < δ) (n : ℕ) :
    (BinaryLength n : ℝ) ≤ (1/(δ*Real.log 2) + 1)*((n : ℝ)+1)^δ := by
  have p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have t : (2 : ℝ)^Nat.log 2 (n+1) ≤ (n : ℝ) + 1 := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
  have h := (Real.log_le_log (by positivity) t).trans (Real.log_le_rpow_div (by positivity) pos)
  rw [Real.log_pow,le_div_iff₀ pos] at h
  unfold BinaryLength
  push_cast
  rw [add_mul,one_mul,one_div,inv_mul_eq_div]
  apply add_le_add _ (Real.one_le_rpow (by simp) pos.le)
  rw [le_div_iff₀ (by positivity)]
  nlinarith

theorem run_bound {δ C : ℝ} (pos : 0 < δ) (nn : 0 ≤ C) (n : ℕ) :
    (RunLimit (⌈C*((n : ℝ)+1)^δ⌉₊+1) (BinaryLength n) : ℝ) ≤
      14 * (C+2) * (1/(δ*Real.log 2)+1)^2 * ((n : ℝ)+1)^(δ+δ+δ) := by
  let t := BinaryLength n
  let c := ⌈C*((n : ℝ)+1)^δ⌉₊+1
  have a : 1 ≤ t := Nat.succ_pos _
  have b : 1 ≤ c := Nat.succ_pos _
  have z : RunLimit c t ≤ 14*c*t^2 := by
    unfold RunLimit FeeFactor
    have s : t ≤ c*t := Nat.le_mul_of_pos_left _ b
    have v : c*t ≤ c*t*t := Nat.le_mul_of_pos_right _ a
    nlinarith
  have j : (c : ℝ) ≤ (C+2)*((n : ℝ)+1)^δ := by
    have r := Nat.ceil_lt_add_one (show 0 ≤ C*((n : ℝ)+1)^δ by positivity)
    have q := Real.one_le_rpow (show (1 : ℝ) ≤ n+1 by simp) pos.le
    unfold c
    push_cast
    nlinarith
  have d := length_bound pos n
  calc
    _ ≤ (14 : ℝ) * c * (t : ℝ)^2 := by
      change (RunLimit c t : ℝ) ≤ _
      exact_mod_cast z
    _ ≤ 14 * ((C+2)*((n : ℝ)+1)^δ) * ((1/(δ*Real.log 2) + 1)*((n : ℝ)+1)^δ)^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left j (by norm_num)) (pow_le_pow_left₀ (by positivity) d 2)
        (by positivity) (by positivity)
    _ = _ := by rw [Real.rpow_add (by positivity),Real.rpow_add (by positivity)]; ring

variable {X : Type} [Fintype X] {R : X → X → Prop} {U : Finset X} {c : ℕ} {l : List X}

theorem greedy_runs (trace : TraceSlope R c) (pc : 0 < c)
    (h : GreedyList R U (fun _ => 1) l) (z : X) :
    Starts (fun x => R x z) False l ≤ RunLimit c (BinaryLength (Fintype.card X)) := by
  let t := BinaryLength (Fintype.card X)
  have p : Fintype.card X + 1 < 2^t := Nat.lt_pow_succ_log_self (by decide) _
  have b : U.card+1 ≤ 2^t := (Nat.add_le_add_right (card_le_univ _) 1).trans p.le
  have few : U.card^2 < 2^(2*t) := by
    rw [Nat.mul_comm 2 t,pow_mul]
    exact Nat.pow_lt_pow_left (by omega) (by decide)
  have a := greedy_potential trace pc few h z
  rw [one_mul,sum_const,smul_eq_mul,mul_one,card_univ] at a
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  refine a.trans ?_
  change 2*(Fintype.card X*(U.card+1)^FeeFactor c (2*t)) ≤ 2^(RunLimit c t)
  rw [RunLimit,pow_add,pow_add,pow_one,pow_mul,mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left b _))

end
end SparseFO
