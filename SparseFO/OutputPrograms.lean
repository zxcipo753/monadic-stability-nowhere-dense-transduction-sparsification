module
public import SparseFO.OutputTables

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} {I A U B X N : Type} {n : ℕ}

variable [DecidableEq I] [Finite A] (F : Description L I A U B)
    (c : SymbolIndex L) [DecidableEq X] (H : FiniteTable X)
    (layout : LayoutCode A) (e : CandidateOrder I A X n)

abbrev SuppliedData (c : SymbolIndex L) (H : FiniteTable X) := DecodedModel c (TableModel H)

def CellTest : Cell I U B (L 0) → Bare L (A ⊕ A)
  | .live i => .subst id Sum.inl (QDom F.book i)
  | .same i j => BookEqual F.book i j
  | .mark i u => .subst id (fun p => .inl p.2) ((UnaryExpr F u).code (Point i))
  | .edge i j b => BookBinary (PairExpr F b) i j
  | .truth r => .atom r Fin.elim0

def RenderCode (layout : LayoutCode A) : OutputCode I U B (L 0) :=
  fun a => Serialize c (CellTest F a) Empty.elim (fun k => (layout.pos k).val)

theorem inspect_cell (d : Cell I U B (L 0)) (i j : Fin n) :
    (InspectCell H layout (RenderCode F c layout) e d i j).1 = true ↔
      Interp (SuppliedData c H) (CellTest F d) (Sum.elim (e i).2 (e j).2) := by
  apply (check_code _ _ _).trans
  apply (serialize_truth c (TableModel H) _ Empty.elim _ _ Empty.elim (fun k => k.elim)).trans
  have eq : Lookup H.point (Arguments layout (e i).2 (e j).2) ∘ (fun k => (layout.pos k).val) =
      Sum.elim (e i).2 (e j).2 := by
    funext k
    simpa [Arguments] using lookup_front H.point (Sum.elim (e i).2 (e j).2 ∘ layout.pos.symm)
      [] (layout.pos k)
  exact iff_of_eq (congrArg (Interp (SuppliedData c H) (CellTest F d)) eq)

def SuppliedRow (i : Fin n) (y : QNode F.book (SuppliedData c H)) :=
  PresentsNode F.book (SuppliedData c H) (e i).1 (e i).2 y

theorem scan_rows : RowsCorrect (ScanRows H layout (RenderCode F c layout) e) (SuppliedRow F c H e) := by
  constructor
  · intro i
    refine (inspect_cell _ _ _ _ _ _ i i).trans ?_
    exact ⟨fun g => ⟨_,g,rfl⟩,fun ⟨_,a,_⟩ => a⟩
  · intro i j
    exact (inspect_cell _ _ _ _ _ _ i j).trans (book_equal F.book _ _ _ _ _)
  · intro y
    obtain ⟨v,g⟩ := code_onto F.book y
    exact ⟨e.symm (y.1,v),by unfold SuppliedRow; rw [e.apply_symm_apply]; exact g⟩
  exact fun _ _ _ => code_single _

abbrev ResultRows := SavedRows H layout (RenderCode F c layout) e
abbrev ToNode := RowValue (scan_rows F c H layout e)
def StartRow := e.symm (F.book.real,fun _ => H.point)
abbrev PackedFacts := ReadBits (EmitBits H layout (RenderCode F c layout) e (StartRow F H e))

theorem packed_marks (u x) : (PackedFacts F c H layout e).unary u x ↔
    (LocalFacts F (SuppliedData c H)).unary u (ToNode F c H layout e x) := by
  apply (inspect_cell F c H layout e (.mark (e x).1 u) x x).trans
  exact (UnaryExpr F u).sound _ (Point (e x).1) (fun z => (e x).2 z.2)
    (Point (ToNode F c H layout e x)) (fun _ => row_value (scan_rows F c H layout e) x)

theorem packed_edges (b x y) : (PackedFacts F c H layout e).binary b x y ↔
    (LocalFacts F (SuppliedData c H)).binary b (ToNode F c H layout e x) (ToNode F c H layout e y) :=
  (inspect_cell F c H layout e (.edge (e x).1 (e y).1 b) x y).trans
    (book_binary_at (PairExpr F b) (row_value (scan_rows F c H layout e) x)
      (row_value (scan_rows F c H layout e) y))

theorem packed_bits (r) : (PackedFacts F c H layout e).bit r ↔
    (LocalFacts F (SuppliedData c H)).bit r := by
  apply (inspect_cell F c H layout e (.truth r) _ _).trans
  exact iff_of_eq (congrArg (SuppliedData c H 0 r) (funext fun j => j.elim0))

end
end SparseFO
