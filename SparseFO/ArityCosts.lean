module
public import SparseFO.PrefixSummation

@[expose] public section
open Function Finset
namespace SparseFO
noncomputable section

/-- k counts the excess over arity two. At the bottom level there is
no recursive call. The functions may majorize multiple vocabularies. -/
def ArityCosts (f : ℕ → ℕ → ℝ) :=
  ExtensionEstimate (f 0) (fun _ => 0) 2 ∧
  ∀ k, ExtensionEstimate (f (k+1)) (f k) ((k:ℝ)+3)

variable {f : ℕ → ℕ → ℝ}

theorem arity_costs (r : ArityCosts f) (k : ℕ) :
    PowerEstimate (f k) ((k:ℝ)+3) := by
  induction k with
  | zero =>
    have z : PowerEstimate (fun _ => 0) 2 :=
      fun _ _ => ⟨0,le_rfl,fun _ => by simp⟩
    convert extension_estimate (by norm_num) r.1 z using 1
    norm_num
  | succ k ih =>
    rw [Nat.cast_add_one,show (k:ℝ)+1+3 = k+3+1 by ring]
    exact extension_estimate (by linarith [Nat.cast_nonneg (α := ℝ) k]) (r.2 k) ih

theorem dense_time (r : ArityCosts f) (k : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n l : ℕ, n^(k+2) ≤ l →
      f k n ≤ C*((l:ℝ)+2)^(1+1/((k:ℝ)+2)+ε) ∧
      f k n ≤ C*((l:ℝ)+2)^(3/2+ε) := by
  have a : 0 < k+2 := by omega
  have u : (0:ℝ) < ↑(k+2) := by exact_mod_cast a
  obtain ⟨C,c,t⟩ := arity_costs r k ((↑(k+2):ℝ)*ε) (by positivity)
  refine ⟨C*((3:ℝ)^(k+2))^((1:ℝ)+1/((k:ℝ)+2)+ε),by positivity,?_⟩
  intro n l len
  have v := t n
  have e : (k:ℝ)+3 = (↑(k+2):ℝ)+1 := by push_cast; ring
  rw [e] at v
  have g := dense_conversion a len p c v
  rw [show (↑(k+2):ℝ) = k+2 by push_cast; rfl] at g
  refine ⟨g,g.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by linarith [Nat.cast_nonneg (α := ℝ) l]) ?_) (by positivity))⟩
  have b : 1/((k:ℝ)+2) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) k])
  linarith

end
end SparseFO
