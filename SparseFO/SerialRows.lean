module
public import SparseFO.SerialFormulas

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    (G : SchemeData L) [SchemeWiring G] (c : SymbolIndex L) {m w : ℕ} (x : Fin m)

def serialCellGate (z : OutputCell G) (i j : RowId G m) :=
  serialFormulaGate c x (installed (cellOps G c z))
    (Arguments (generatedLayout G) (rowsRadix G m i).2 (rowsRadix G m j).2)

def serialEarlierGate (i j : RowId G m) :=
  Circuit.both (bitLiteral (decide (j < i))) (serialCellGate G c x
    (.same (rowsRadix G m j).1 (rowsRadix G m i).1) j i)

def serialKeepGate (i : RowId G m) :=
  Circuit.both (serialCellGate G c x (.live (rowsRadix G m i).1) i i)
    (.neg (anyBits (serialEarlierGate G c x i) (List.finRange (rowTotal G m))))

variable (D : InputFamily L m)

theorem serial_cell_gate (z : OutputCell G) (i j : RowId G m) :
    RunBits (serialInput D) (serialCellGate G c x z i j) =
    rowArray G c (loadInput c x (sendInput D)) x z i j := by
  rw [serialCellGate,(cell_ops _ _ _).1]
  exact (serial_formula_gate c x D _ _).trans (tape_eval _ _ _ _).symm

theorem serial_keep_gate (i : RowId G m) :
    RunBits (serialInput D) (serialKeepGate G c x i) =
      FirstRow (rowTests G c (loadInput c x (sendInput D)) x) i := by
  apply Bool.eq_iff_iff.mpr
  rw [serialKeepGate,RunBits,Bool.and_eq_true,RunBits,Bool.not_eq_true',← Bool.not_eq_true,
    any_bits,first_row]
  simp only [serialEarlierGate,RunBits,(bit_literal _ _).1,serial_cell_gate,List.mem_finRange,
    Bool.and_eq_true,true_and,decide_eq_true_eq,not_exists,not_and]
  rfl

variable [Fintype (L 0)]

theorem serial_cell_plan (a : Fits L w) (z : OutputCell G) (i j : RowId G m) :
    (bitCode (serialCellGate G c x z i j)).length ≤ (cellPlan G c w).atSize m := by
  rw [serialCellGate,(cell_ops _ _ _).1]
  exact loops_join (fun b => formulaPlan L w (generatedCells c G (generatedLayout G) b)) z
      (serial_formula_plan c x a _ _)

theorem serial_keep_plan (a : Fits L w) (i : RowId G m) :
    (bitCode (serialKeepGate G c x i)).length ≤ (keepPlan G c w).atSize m := by
  have h (j : RowId G m) : (bitCode (serialEarlierGate G c x i j)).length ≤
      (((LoopBound.fixed 2).plus (cellPlan G c w)).plus (.fixed 1)).atSize m := by
    rw [serialEarlierGate,bitCode,List.length_append,List.length_append,List.length_singleton]
    exact loops_plus (loops_plus ((bit_literal (fun _ => false) _).2.trans
      (loops_fixed _ _)) (serial_cell_plan G c x a _ _ _)) (loops_fixed _ _)
  have b := (any_length _ (List.finRange (rowTotal G m)) h).trans
    (loops_plus (loops_times (by rw [List.length_finRange]; exact radix_limit G m)
      (loops_plus le_rfl (loops_fixed 5 m))) (loops_fixed 2 m))
  simp only [serialKeepGate,bitCode,List.length_append,List.length_singleton]
  rw [← Nat.add_assoc,Nat.add_assoc _ 1 1]
  exact loops_plus (loops_plus (serial_cell_plan G c x a _ _ _) b) (loops_fixed _ _)

end SparseFO
