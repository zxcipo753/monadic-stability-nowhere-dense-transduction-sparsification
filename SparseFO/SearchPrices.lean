module
public import SparseFO.OnlineLoop

@[expose] public section
open Function Finset
namespace SparseFO
variable {m : ℕ} {d : BitFiles} {s : LoopBound}
    (setup : ℕ → ℕ) (src : TrialSource)

def oneTrialPlan (s : LoopBound) (j : ℕ) :=
  let p := readPrinted src j
  let h := setup j + (j+2) + frameDuration (src j)
  ((LoopBound.fixed (h + frameTicks p.1 p.2)).plus (fileLimit s p.1)).plus (fileLimit s p.2)

theorem one_trial_plan (u : inputCells d ≤ s.atSize m) (j : ℕ) :
    trialWork setup src m d j ≤ (oneTrialPlan setup src s j).atSize m := by
  unfold trialWork oneTrialPlan
  dsimp only
  apply loops_plus (loops_plus (loops_fixed _ _) (file_time u _))
  split
  · exact file_time u _
  exact Nat.zero_le _

def sequentialPlan (s : LoopBound) : ℕ → ℕ → LoopBound
  | 0,_ => .fixed 0
  | k+1,j => (oneTrialPlan setup src s j).plus (sequentialPlan s k (j+1))

theorem sequential_plan (u : inputCells d ≤ s.atSize m) {j r : ℕ} {z : AnswerFile}
    (t : ReachesOutput (advanceTrial src m d) j r z) (k : ℕ) (l : r ≤ k)
    (h : StopsAt (advanceTrial src m d) j) :
    executionWork (advanceTrial src m d) (trialWork setup src m d) j h ≤
      (sequentialPlan setup src s k j).atSize m := by
  induction t generalizing k with
  | @last j y e =>
    cases k with
    | zero => omega
    | succ k =>
      rw [executionWork,sequentialPlan]
      apply loops_plus (one_trial_plan setup src u _)
      split
      · exact Nat.zero_le _
      next f => simp [e] at f
  | @next j a r y e _ ih =>
    have b : a = j+1 := by
      rw [advance_trial] at e
      split at e
      · contradiction
      exact (Sum.inr.inj e).symm
    subst a
    cases k with
    | zero => omega
    | succ k =>
      rw [executionWork,sequentialPlan]
      apply loops_plus (one_trial_plan setup src u _)
      split
      next f => simp [e] at f
      next f =>
        obtain rfl := Sum.inr.inj (e.symm.trans f)
        exact ih k (by omega) _

theorem search_price (u : inputCells d ≤ s.atSize m) {i : ℕ}
    (ok : acceptsTrial src m d i = true) (first : ∀ j < i, acceptsTrial src m d j ≠ true)
    (k : ℕ) (l : i < k) (h : StopsAt (advanceTrial src m d) 0) :
    runSearch src m d h = initialAnswer src m d i ∧
      searchWork setup src m d h ≤ (sequentialPlan setup src s k 0).atSize m := by
  have t := first_acceptance ok first 0 (Nat.zero_le _)
  exact ⟨run_until h t,sequential_plan setup src u t k (by omega) h⟩

end SparseFO
