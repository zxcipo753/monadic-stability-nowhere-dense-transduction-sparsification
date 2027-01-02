module
public import SparseFO.TapePrograms
public import SparseFO.GeneratedRun

@[expose] public section
open Function Finset
namespace SparseFO
variable {m n : ℕ} (s : InputTape m) (x : Fin m) {L : ℕ → Type} (c : SymbolIndex L)
    (G : SchemeData L) [SchemeWiring G]
    (e : CandidateOrder G.tags G.slots (Fin m) n)

def tapeCell (z : Cell G.tags G.marks G.labels (L 0)) (i j : Fin n) :=
  tapeEval s x (generatedCells c G (generatedLayout G) z)
    (Arguments (generatedLayout G) (e i).2 (e j).2)

def tapeMatrix : OutputMatrix G n := fun z i j => (tapeCell s x c G e z i j).1

theorem tape_matrix : tapeMatrix s x c G e =
    generatedMatrix c (tapeTable s x) (generatedLayout G) e :=
  funext fun _ => funext fun _ => funext fun _ => tape_eval s x _ _

section
variable [Fintype (L 0)]

def matrixWork :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ z : Cell G.tags G.marks G.labels (L 0),
    ((tapeCell s x c G e z i j).2 + 1)

def matrixBudget (T : LoopBound) :=
  let r := CandidateBound G.tags G.slots
  let d := LoopBound.fixed (Fintype.card (Cell G.tags G.marks G.labels (L 0)))
  let p := generatedCells c G (generatedLayout G)
  r.times (r.times (d.times (LoopBound.join fun z => (evalBudget T (p z)).plus (.fixed 1))))

theorem matrix_work (T : LoopBound) (h : tapeSpace s ≤ T.atSize m) :
    matrixWork s x c G e ≤ (matrixBudget c G T).atSize m := by
  have len : Fintype.card (Fin n) ≤ (CandidateBound G.tags G.slots).atSize m := by
    rw [Fintype.card_fin]
    simpa only [tapeTable,List.length_finRange] using row_budget (tapeTable s x) e
  let p := generatedCells c G (generatedLayout G)
  exact loop_sum _ len (fun i => loop_sum _ len (fun j => loop_sum _ (loops_fixed _ _)
    (fun z => loops_join (fun z => (evalBudget T (p z)).plus (.fixed 1)) z
      (loops_plus (tape_cost s x T h (p z)
        (Arguments (generatedLayout G) (e i).2 (e j).2)) (loops_fixed _ _)))))

end
variable [Encodable (Σ n, L n)] [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    {w : ℕ} (a : Fits L w)

def tapeTest (i : ℕ) := tapeEval s x (generatedPrefix c a i) []

theorem tape_test (i : ℕ) : (tapeTest s x c a i).1 =
    DirectBits c a (tapeTable s x) i := tape_eval s x _ _

theorem tape_halts : ∃ i, (tapeTest s x c a i).1 = true := by
  obtain ⟨i,t⟩ := bits_exist c a (tapeTable s x)
  exact ⟨i,(tape_test s x c a i).trans t⟩

def tapeIndex := Nat.find (tape_halts s x c a)

theorem tape_index : tapeIndex s x c a = DirectIndex c a (tapeTable s x) := by
  apply le_antisymm
  · exact Nat.find_min' (tape_halts s x c a) ((tape_test _ _ _ _ _).trans
      (Nat.find_spec (bits_exist c a (tapeTable s x))))
  exact Nat.find_min' (bits_exist c a (tapeTable s x)) ((tape_test _ _ _ _ _).symm.trans
    (Nat.find_spec (tape_halts s x c a)))

def scanWork :=
  ∑ i ∈ range (tapeIndex s x c a + 1), ((tapeTest s x c a i).2 + 1)

def scanBudget (k : ℕ) (T : LoopBound) :=
  (LoopBound.fixed (k+1)).times (LoopBound.join fun i : Fin (k+1) =>
    (evalBudget T (generatedPrefix c a i)).plus (.fixed 1))

theorem scan_work (T : LoopBound) (h : tapeSpace s ≤ T.atSize m)
    {k : ℕ} (le : tapeIndex s x c a ≤ k) :
    scanWork s x c a ≤ (scanBudget c a k T).atSize m := by
  let q := fun i : Fin (k+1) => (evalBudget T (generatedPrefix c a i)).plus (.fixed 1)
  have u (i : ℕ) (hi : i ∈ range (tapeIndex s x c a + 1)) :
      (tapeTest s x c a i).2 + 1 ≤ (LoopBound.join q).atSize m :=
    loops_join q ⟨i,lt_of_lt_of_le (mem_range.mp hi) (Nat.succ_le_succ le)⟩
      (loops_plus (tape_cost s x T h _ _) (loops_fixed _ _))
  refine (sum_le_sum u).trans ?_
  rw [sum_const,card_range,smul_eq_mul]
  exact loops_times ((Nat.succ_le_succ le).trans (loops_fixed _ m)) le_rfl

end SparseFO
