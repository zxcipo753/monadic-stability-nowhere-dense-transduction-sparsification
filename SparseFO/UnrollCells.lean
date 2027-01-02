module
public import SparseFO.UnrollFormula

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] {m w : ℕ}
    (G : SchemeData L) [SchemeWiring G] (c : SymbolIndex L) (x : Fin m)

def rowCharge (m : ℕ) := (2*Fintype.card G.slots+3)*digitPrice (rowTotal G m+m)

def rowChargePlan := (LoopBound.fixed (2*Fintype.card G.slots+3)).times
  (digitPriceBound ((radixLimit G).plus linearSlot))

omit [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] in
theorem row_charge (m : ℕ) : rowCharge G m ≤ (rowChargePlan G).atSize m :=
  loops_times (loops_fixed _ _) (digit_price
    (loops_plus (radix_limit G m) ((Nat.le_succ _).trans (linear_slot _))))

def unrollCell (z : OutputCell G) (i j : RowId G m) :=
  let g := unrollForm c x (installed (cellOps G c z))
      (Arguments (generatedLayout G) (rowsRadix G m i).2 (rowsRadix G m j).2)
  (g.1,g.2 + rowCharge G m)

def unrollEarlier (i j : RowId G m) :=
  let g := unrollCell G c x (.same (rowsRadix G m j).1 (rowsRadix G m i).1) j i
  (Circuit.both (reqLit (decide (j < i))) g.1,g.2 + 2*(rowTotal G m+1))

def unrollKeep (i : RowId G m) :=
  let v := unrollCell G c x (.live (rowsRadix G m i).1) i i
  let h := unrollAny (unrollEarlier G c x i) (List.finRange (rowTotal G m))
  (Circuit.both v.1 (.neg h.1),v.2+h.2)

theorem unroll_cell (z : OutputCell G) (i j : RowId G m) :
    (unrollCell G c x z i j).1 = reqCell G c x z i j :=
  (unroll_form _ _ _ _).1

theorem unroll_keep (i : RowId G m) :
    (unrollKeep G c x i).1 = reqKeep G c x i := by
  simp only [unrollKeep,reqKeep,(unroll_any _ _).1,unrollEarlier,unroll_cell]
  rfl

variable [Fintype (L 0)]

def rowFormPlan (w : ℕ) :=
  (LoopBound.join fun z : OutputCell G =>
    evalBudget (recordsBound c w) (generatedCells c G (generatedLayout G) z)).plus
    (rowChargePlan G)

def priorPlan (w : ℕ) :=
  let q := rowFormPlan G c w
  let b := (LoopBound.fixed 2).times ((radixLimit G).plus (.fixed 1))
  q.plus ((radixLimit G).times (q.plus b))

theorem unroll_cell_cost (a : Fits L w) (z : OutputCell G) (i j : RowId G m) :
    (unrollCell G c x z i j).2 ≤ (rowFormPlan G c w).atSize m := by
  simp only [unrollCell,(cell_ops _ _ _).1]
  exact loops_plus (loops_join (fun b => evalBudget (recordsBound c w)
    (generatedCells c G (generatedLayout G) b)) z (unroll_cost _ _ a _ _)) (row_charge G m)

theorem unroll_keep_cost (a : Fits L w) (i : RowId G m) :
    (unrollKeep G c x i).2 ≤ (priorPlan G c w).atSize m := by
  simp only [unrollKeep,(unroll_any _ _).2]
  apply loops_plus (unroll_cell_cost G c x a _ _ _)
  have len := radix_limit G m
  apply (list_ceiling _ _ _ (fun j => ?_)).trans (loops_times
    (by rw [List.length_finRange]; exact len) le_rfl)
  exact loops_plus (unroll_cell_cost G c x a _ _ _) (loops_times (loops_fixed _ _)
    (loops_plus len (loops_fixed _ _)))

end SparseFO
