module
public import SparseFO.TableProgram

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {n Q k : ℕ} {P J : Type}

theorem gone_read [Fintype J] (D : BlockData n k) :
    (writePins (J := J) (Q := Q) D).out.gone = D.gone := funext (at_table _)

theorem prepare_reads (x₀ : Fin n) (p : MarkProgram n Q P) (S : Finset (Fin n)) :
    (prepareRows x₀ p S).out = columnRun x₀ p S := by
  induction p generalizing S with
  | read => funext a; rw [prepareRows,columnRun,slots_read]
  | combine p f ih =>
    funext a
    simp only [prepareRows,columnRun,slots_read,at_family,at_table,ih]
  | any A p ih =>
    funext a
    simp only [prepareRows,columnRun,slots_read,ih]
  | around A near p ih =>
    funext a
    simp only [prepareRows,columnRun,slots_read,ih,select_table]
  | split D route which p sub ih ih' =>
    funext a
    simp only [prepareRows,columnRun,slots_read,at_family,at_choice,switch_read,
      pins_read,gone_read,ih,ih']
    rfl

end
end SparseFO
