module
public import SparseFO.GuardLoop

@[expose] public section
open Function Finset
namespace SparseFO


variable {q : ℕ → Bool × ℕ} {i k : ℕ} {C : ℕ → ℝ} {B : ℝ}

theorem guard_budget (last : (q i).1 = true) (early : ∀ j < i, (q j).1 = false)
    (stop : i ≤ k) (h : ∀ j ≤ k, (j:ℝ)+2+(q j).2 ≤ C j * B) :
    ∃ t, GuardRun q 0 t i ∧ ReachesOutput (guardNext q) 0 (i+1) i ∧
      (t:ℝ) ≤ (∑ j ∈ Icc 0 k, C j)*B := by
  obtain ⟨t,r⟩ := guard_stop last early 0 (Nat.zero_le _)
  obtain ⟨_,tr,e⟩ := guard_reaches r
  refine ⟨t,r,by simpa only [Nat.sub_zero] using tr,?_⟩
  rw [e,Nat.cast_sum,sum_mul]
  let F := fun j => ((j+2+(q j).2 : ℕ):ℝ)
  have u : ∑ j ∈ Icc 0 i, F j ≤ ∑ j ∈ Icc 0 k, F j :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right stop) (by intros; unfold F; positivity)
  apply u.trans
  unfold F
  apply sum_le_sum
  intro j hj
  push_cast
  exact h j (mem_Icc.mp hj).2

end SparseFO
