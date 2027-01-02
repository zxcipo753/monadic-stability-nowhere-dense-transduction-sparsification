module
public import SparseFO.IntervalLinks

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} (G : SchemeData L) [SchemeWiring G]
    {m : ℕ} (c : SymbolIndex L) (s : InputTape m) (x : Fin m)

abbrev tapePresents := SuppliedRow G.desc c (tapeTable s x) (rowsRadix G m)

theorem tape_rows_correct : RowsCorrect (rowTests G c s x) (tapePresents G c s x) := by
  unfold rowTests rowArray
  rw [tape_matrix,matrix_equal]
  exact scan_rows G.desc c (tapeTable s x) (generatedLayout G) (rowsRadix G m)

def tapeNeighbor (b : G.labels) (i : KeptRow (rowTests G c s x))
    (j : Fin (rowTotal G m)) :=
  rowArray G c s x (.edge (rowsRadix G m i).1 (rowsRadix G m j).1 b) i j

theorem tape_neighbor (b : G.labels) (i : KeptRow (rowTests G c s x))
    (j : Fin (rowTotal G m)) {y} (v : tapePresents G c s x j y) :
    tapeNeighbor G c s x b i j = true ↔
      QBinary (PairExpr G.desc b) (SuppliedData c (tapeTable s x))
        (RowValue (tape_rows_correct G c s x) i) y := by
  unfold tapeNeighbor rowArray
  rw [tape_matrix,matrix_equal]
  exact (inspect_cell _ _ _ _ _ _ _ _).trans
    (book_binary_at (PairExpr G.desc b) (row_value (tape_rows_correct G c s x) i) v)

theorem tape_invariant (b : G.labels) (i : KeptRow (rowTests G c s x)) :
    RowInvariant (tapePresents G c s x) (tapeNeighbor G c s x b i) := by
  intro j k y a d
  exact Bool.eq_iff_iff.mpr ((tape_neighbor G c s x b i j a).trans
    (tape_neighbor G c s x b i k d).symm)

def tapeDirectory := discoverRows (rowTests G c s x) (fun _ => true)
abbrev tapeLinks := foundLinks (tapeNeighbor G c s x)

theorem tape_directory :
    (∀ i, i ∈ (tapeDirectory G c s x).1 ↔
      ∃ k : KeptRow (rowTests G c s x), k.val.val = i) ∧
    (tapeDirectory G c s x).1.Pairwise (· < ·) ∧
    (tapeDirectory G c s x).2 ≤ 1+2*probeHeight (rowTotal G m)*
      Fintype.card (KeptRow (rowTests G c s x)) := by
  have h := tape_rows_correct G c s x
  have u : RowInvariant (tapePresents G c s x) (fun _ => true) := fun _ _ _ _ _ => rfl
  obtain ⟨a,b,d⟩ := discover_rows h u
  refine ⟨fun i => by simpa only [tapeDirectory,rowHit,and_true] using a i,b,?_⟩
  rw [discover_size h u] at d
  simpa [tapeDirectory] using d

theorem tape_links (b : G.labels) (i j : KeptRow (rowTests G c s x)) :
    j.val.val ∈ (tapeLinks G c s x b i).1 ↔
      (portHost G c s x).binary () (.left b i) (.right b j) := by
  apply (found_links _ (tape_rows_correct G c s x) (tape_invariant G c s x) b i j).trans
  exact ⟨fun a => ⟨rfl,a⟩,fun a => a.2⟩

end SparseFO
