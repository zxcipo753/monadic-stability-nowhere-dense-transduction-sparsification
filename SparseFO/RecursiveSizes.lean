module
public import SparseFO.LevelEstimate

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

theorem iterated_slope {C x ε : ℝ} (nn : 0 ≤ C) (pos : 0 < ε) (u : 1 ≤ x) (h : ℕ) :
    (1+2*(C*x^(ε/((h:ℝ)+1))))^h ≤ (1+2*C)^h * x^ε := by
  let δ := ε/((h:ℝ)+1)
  have d : 0 < δ := by unfold δ; positivity
  have n : 0 ≤ x := by linarith
  have j : δ * (h:ℝ) ≤ ε := by
    unfold δ
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith
  have b : 1+2*(C*x^δ) ≤ (1+2*C)*x^δ := by
    linarith [Real.one_le_rpow u d.le]
  apply le_trans (pow_le_pow_left₀ (by positivity) b h)
  rw [mul_pow,← Real.rpow_mul_natCast n]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le u j) (by positivity)

/-- Moments of node and cluster sizes in the actual deletion recursion.
Take p = 0 for the scans and p = 1 for the quadratic tables. -/
theorem recursive_sizes {K : ∀ X : Type, (X → X → Prop) → Prop} (nd : NowhereDense K)
    (r : ℕ) {ε : ℝ} (eps : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (X : Type) [Fintype X] (G : X → X → Prop), K X G → ∀ s : Simple G,
      (∃ W, VolumeTree s r (FreshRun G (3*r) univ) W) ∧
      ∀ W, VolumeTree s r (FreshRun G (3*r) univ) W →
        ∀ p, (W p : ℝ) ≤ D * ((Fintype.card X : ℝ)+1)^((p:ℝ)+1+ε) := by
  obtain ⟨h,lim⟩ := bounded_deletions nd (3*r)
  have d : 0 < ε/((h:ℝ)+1) := by positivity
  obtain ⟨C,nn,t⟩ := volume_slope nd r d
  refine ⟨(1+2*C)^h,by positivity,?_⟩
  intro X _ G m s
  refine ⟨volume_exists s _,?_⟩
  intro W tree p
  have b := volume_depth (t X G m s) (by positivity) (lim X G m s) tree p
  rw [Nat.sub_zero,card_univ,← pow_succ'] at b
  let x : ℝ := (Fintype.card X : ℝ)+1
  have a : 1 ≤ x := by unfold x; simp
  have v : (Fintype.card X : ℝ)^(p+1) ≤ x^(p+1) :=
    pow_le_pow_left₀ (by positivity) (by unfold x; linarith) _
  refine b.trans (le_trans (mul_le_mul v (iterated_slope nn eps a h)
    (by positivity) (pow_nonneg (by linarith) _)) ?_)
  change x^(p+1)*((1+2*C)^h*x^ε) ≤ (1+2*C)^h*x^((p:ℝ)+1+ε)
  rw [Real.rpow_add (by linarith),← Nat.cast_add_one,Real.rpow_natCast]
  exact le_of_eq (by ring)

end
end SparseFO
