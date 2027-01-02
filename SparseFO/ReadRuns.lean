module
public import SparseFO.RowRuns

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
section

variable {X : Type} {h : ℕ} (q : X → Bool) (x : ℕ)

theorem hit_initial (l : List X) (o i : ℕ) (p : o ≤ i) (t : i < RunEnd q o l) :
    RunHit q o l i = true := by
  induction l generalizing o with
  | nil => exact (t.not_ge p).elim
  | cons u l ih =>
    rw [RunEnd] at t
    split at t
    · rw [RunHit]
      split
      · assumption
      exact ih _ (by omega) t
    exact (t.not_ge p).elim

theorem read_run (l : List X) (o i : ℕ) (p : Bool) (t : FeeTree X h) (v : i < 2^h) :
    ReadFee (RunFees q x o l p t).1 0 i =
      if RunHit q o l i ∧ ¬(p = true ∧ o ≤ i ∧ i < RunEnd q o l)
      then RaiseKey x (ReadFee t 0 i) else ReadFee t 0 i := by
  induction l generalizing o p t with
  | nil => simp [RunFees,RunHit]
  | cons u l ih =>
    rw [RunFees,RunHit,RunEnd]
    have e := run_end_le q l (o+1)
    have z : o = i → RunHit q (o+1) l i = false := fun d => hit_earlier _ _ (by omega)
    have y : o+1 ≤ i → i < RunEnd q (o+1) l → RunHit q (o+1) l i = true :=
      hit_initial q l _ _
    cases a : q u <;> cases p <;> simp only [Bool.not_false,Bool.not_true,Bool.false_and,
      Bool.true_and,ite_true,Bool.false_eq_true,ite_false,ih]
    all_goals
      try rw [read_add_fee _ _ _ _ _ _ (Nat.zero_le _) (by simpa)]
    all_goals
      by_cases g : o = i
      · have j := z g
        simp only [g,ite_true] at *
        split_ifs <;> first | rfl | omega | simp_all
      rw [ite_eq_right g]
      split_ifs <;> first | rfl | omega | (exfalso; simp_all)
    all_goals omega

end
end SparseFO
