module
public import SparseFO.BitFormulas
public import SparseFO.ZContracts

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    (G : SchemeData L) [SchemeWiring G] (c : SymbolIndex L) {m w : ℕ} (x : Fin m)

abbrev RowId (G : SchemeData L) [SchemeWiring G] (m : ℕ) := Fin (rowTotal G m)
abbrev OutputCell (G : SchemeData L) := Cell G.tags G.marks G.labels (L 0)

def cellGate (z : OutputCell G) (i j : RowId G m) :=
  formulaGate c x (generatedCells c G (generatedLayout G) z)
    (Arguments (generatedLayout G) (rowsRadix G m i).2 (rowsRadix G m j).2)

def earlierGate (i j : RowId G m) :=
  Circuit.both (bitLiteral (decide (j < i))) (cellGate G c x
    (.same (rowsRadix G m j).1 (rowsRadix G m i).1) j i)

def keepGate (i : RowId G m) :=
  Circuit.both (cellGate G c x (.live (rowsRadix G m i).1) i i)
    (.neg (anyBits (earlierGate G c x i) (List.finRange (rowTotal G m))))

variable (D : InputFamily L m)

theorem cell_gate (z : OutputCell G) (i j : RowId G m) :
    RunBits (bitInput D) (cellGate G c x z i j) =
    rowArray G c (loadInput c x (sendInput D)) x z i j :=
  (formula_gate c x D _ _).trans (tape_eval _ _ _ _).symm

theorem keep_gate (i : RowId G m) :
    RunBits (bitInput D) (keepGate G c x i) =
      FirstRow (rowTests G c (loadInput c x (sendInput D)) x) i := by
  apply Bool.eq_iff_iff.mpr
  rw [keepGate,RunBits,Bool.and_eq_true,RunBits,Bool.not_eq_true',← Bool.not_eq_true,
    any_bits,first_row]
  simp only [earlierGate,RunBits,(bit_literal _ _).1,cell_gate,List.mem_finRange,
    Bool.and_eq_true,true_and,decide_eq_true_eq,not_exists,not_and]
  rfl

variable [Fintype (L 0)]

def cellPlan (w : ℕ) :=
  LoopBound.join fun z : OutputCell G => formulaPlan L w (generatedCells c G (generatedLayout G) z)

def keepPlan (w : ℕ) :=
  let p := cellPlan G c w
  let b := (((LoopBound.fixed 2).plus p).plus (.fixed 1)).plus (.fixed 5)
  (p.plus (((radixLimit G).times b).plus (.fixed 2))).plus (.fixed 2)

theorem cell_plan (a : Fits L w) (z : OutputCell G) (i j : RowId G m) :
    (bitCode (cellGate G c x z i j)).length ≤ (cellPlan G c w).atSize m :=
  loops_join (fun b => formulaPlan L w (generatedCells c G (generatedLayout G) b)) z
    (formula_plan c x a _ _)

theorem keep_plan (a : Fits L w) (i : RowId G m) :
    (bitCode (keepGate G c x i)).length ≤ (keepPlan G c w).atSize m := by
  have h (j : RowId G m) : (bitCode (earlierGate G c x i j)).length ≤
      (((LoopBound.fixed 2).plus (cellPlan G c w)).plus (.fixed 1)).atSize m := by
    rw [earlierGate,bitCode,List.length_append,List.length_append,List.length_singleton]
    exact loops_plus (loops_plus ((bit_literal (fun _ => false) _).2.trans
      (loops_fixed _ _)) (cell_plan G c x a _ _ _)) (loops_fixed _ _)
  have b := (any_length _ (List.finRange (rowTotal G m)) h).trans
    (loops_plus (loops_times (by rw [List.length_finRange]; exact radix_limit G m)
      (loops_plus le_rfl (loops_fixed 5 m))) (loops_fixed 2 m))
  simp only [keepGate,bitCode,List.length_append,List.length_singleton]
  rw [← Nat.add_assoc,Nat.add_assoc _ 1 1]
  exact loops_plus (loops_plus (cell_plan G c x a _ _ _) b) (loops_fixed _ _)

end SparseFO
