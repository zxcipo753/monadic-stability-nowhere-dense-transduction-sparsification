module
public import SparseFO.PrefixQueries

@[expose] public section
open Function Finset
namespace SparseFO
noncomputable section

/-- A bound with arbitrary positive slack, in the size of the universe. -/
def PowerEstimate (f : ℕ → ℝ) (b : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, f n ≤ C*((n:ℝ)+2)^(b+ε)

/-- The local cost includes the slice tables and all queries at the
prefix. The initial cost also includes the final sentence. -/
def ExtensionEstimate (f g : ℕ → ℝ) (b : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    ∃ (size : Fin n → ℕ) (prep : ℝ) (localWork : Fin n → ℝ),
      f n ≤ prep + ∑ i, (localWork i + g (size i)) ∧
      prep ≤ C*((n:ℝ)+2)^(b+δ) ∧
      ∀ i, localWork i ≤ C*((n:ℝ)+2)^(b+δ) ∧
        (size i:ℝ)+2 ≤ C*((n:ℝ)+2)^(1+δ)

theorem charge_prefixes {n : ℕ} {a B T b : ℝ} {u : Fin n → ℝ}
    (p : 0 ≤ B) (q : 0 ≤ T)
    (init : a ≤ B*((n:ℝ)+2)^b)
    (step : ∀ i, u i ≤ T*((n:ℝ)+2)^b) :
    a + ∑ i, u i ≤ (B+T)*((n:ℝ)+2)^(b+1) := by
  apply (add_le_add init (sum_le_sum (s := univ) fun i _ => step i)).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Real.rpow_add_one (by positivity)]
  have m : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have d : 0 ≤ ((n:ℝ)+2)^b := by positivity
  nlinarith [mul_nonneg (mul_nonneg m p) d,mul_nonneg p d,mul_nonneg q d]

theorem extension_estimate {f g : ℕ → ℝ} {b : ℝ} (bp : 1 ≤ b)
    (step : ExtensionEstimate f g b) (bound : PowerEstimate g b) :
    PowerEstimate f (b+1) := by
  intro ε p
  let δ := innerSlack b ε
  obtain ⟨d,t⟩ := inner_slack bp p
  obtain ⟨C,c,r⟩ := step δ d
  obtain ⟨D,h,y⟩ := bound δ d
  have small : δ ≤ ε := by
    have := t b bp le_rfl
    change (1+δ)*(b+δ) ≤ b+ε at this
    change 0 < δ at d
    nlinarith
  refine ⟨C+(C+D*C^(b+δ)),by positivity,?_⟩
  intro n
  obtain ⟨s,a,l,price,first,localStep⟩ := r n
  have one : 1 ≤ (n:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have changeExp := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one
    (add_le_add_right small b)) c
  rw [show b+1+ε = b+ε+1 by ring]
  apply price.trans
  refine charge_prefixes c (by positivity) (first.trans changeExp) ?_
  intro i
  rw [add_mul]
  exact add_le_add ((localStep i).1.trans changeExp)
    (host_substitution c h d bp (t b bp le_rfl) one (by positivity)
      (localStep i).2 (y (s i)))

end
end SparseFO
