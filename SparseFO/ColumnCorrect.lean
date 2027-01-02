module
public import SparseFO.ColumnRun

@[expose] public section
open Function Finset
namespace SparseFO
noncomputable section
variable {n Q : ℕ} {P : Type}

theorem column_correct (x₀ : Fin n) {p : MarkProgram n Q P} {S u}
    (h : FitsRows p S u) (a b : MarkInput n P) (t : inputEq S a b) :
    sameColumn S u (columnRun x₀ p S a) (runMarks p b) := by
  induction h with
  | read j S =>
    rw [columnRun]
    apply store_simulation (.read j S)
    rw [runMarks]
    exact fun x m => t _ _ (m rfl)
  | combine tab good ih =>
    rw [columnRun]
    apply store_simulation (.combine tab good)
    rw [runMarks]
    intro x m
    apply congrArg tab
    funext i
    rw [stored_array]
    exact ih i a b t x m
  | any u good ih =>
    rw [columnRun]
    apply store_simulation (.any u good)
    rw [runMarks]
    intro _ _
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq]
    exact exists_congr fun x => and_congr_right fun m => by rw [ih a b t x (fun _ => m)]
  | around r good ih =>
    rw [columnRun]
    apply store_simulation (.around r good)
    rw [runMarks,select_equal (ih a b t)]
    exact fun _ _ => rfl
  | @split P I J _ _ k D route which src sub S base inside removed routed next prev children =>
    have old : inputEq S (storedArray fun j => columnRun x₀ (src j) S a)
        (fun j => runMarks (src j) b) := by
      intro j x m
      rw [stored_array]
      exact prev j a b t x (fun _ => m)
    rw [columnRun]
    apply store_simulation (.split base inside removed routed next)
    rw [runMarks]
    intro x m
    dsimp only
    rw [stored_array]
    rw [stored_array,stored_replies old _ (removed _)]
    exact children (route x) (which x) _ _ _
      (fun j y h => frozen_eq old _ _ (inside _ h) j) x (routed x (m rfl))

theorem column_univ (x₀ : Fin n) {p : MarkProgram n Q P} {u}
    (h : FitsRows p univ u) (a : MarkInput n P) :
    columnRun x₀ p univ a = runMarks p a :=
  funext fun x => column_correct x₀ h a a (fun _ _ _ => rfl) x (fun _ => mem_univ _)

end
end SparseFO
