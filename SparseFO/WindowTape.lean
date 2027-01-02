module
public import SparseFO.WindowFormula

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} {A : Type} [Finite A]

def anchored (f : Bare L (A ⊕ A)) : RealFO L A A :=
  .ex (.conj (.allOf fun j => .mark j (.inl j)) (liftBare f))

theorem anchored_at {X : Type} (D : StructureOn L X) (f : Bare L (A ⊕ A))
    (v w : A → X) :
    RealSat D (anchored f) (fun i => {v i}) w ↔ Interp D f (Sum.elim v w) := by
  change (∃ u, (∀ i, u i ∈ ({v i} : Finset X)) ∧ RealSat D (liftBare f)
    (fun i => {v i}) (Sum.elim u w)) ↔ _
  simp only [mem_singleton,← funext_iff,lift_bare,exists_eq_left]

variable (G : SchemeData L) [SchemeWiring G] {m : ℕ} (c : SymbolIndex L) (s : InputTape m)
    (x : Fin m)

abbrev tapeModel := SuppliedData c (tapeTable s x)

theorem tape_question (test : G.tags → RealFO L G.slots G.slots)
    (p : G.slots → Finset (Fin m)) (q : Fin (rowTotal G m) → Bool)
    (yes : ∀ i, q i = true ↔ RealSat (tapeModel c s x) (test (rowsRadix G m i).1) p
      (rowsRadix G m i).2) (l u : ℕ) :
    RealSat (tapeModel c s x)
      (windowQuestion (QDom G.desc.book) (BookEqual G.desc.book) test)
      (windowMarks l u p) Empty.elim ↔ rowWindow (rowTests G c s x) q l u = true := by
  apply window_question _ _ _ _ x _ _ _ _ _ _ _ yes
  · intro i
    change rowArray G c s x _ i i = true ↔ _
    unfold rowArray
    rw [tape_matrix,matrix_equal]
    exact inspect_cell G.desc c (tapeTable s x) (generatedLayout G) (rowsRadix G m)
      (.live (rowsRadix G m i).1) i i
  intro i j
  change rowArray G c s x _ i j = true ↔ _
  unfold rowArray
  rw [tape_matrix,matrix_equal]
  exact inspect_cell G.desc c (tapeTable s x) (generatedLayout G) (rowsRadix G m)
    (.same (rowsRadix G m i).1 (rowsRadix G m j).1) i j

def pointWindow := windowQuestion (QDom G.desc.book) (BookEqual G.desc.book)
  (fun _ => .allOf (I := Empty) Empty.elim)

def linkWindow (b : G.labels) (i : G.tags) :=
  windowQuestion (QDom G.desc.book) (BookEqual G.desc.book)
    (fun k => anchored (BookBinary (PairExpr G.desc b) i k))

theorem point_window (l u : ℕ) :
    RealSat (tapeModel c s x) (pointWindow G) (windowMarks l u (fun _ => ∅)) Empty.elim ↔
      rowWindow (rowTests G c s x) (fun _ => true) l u = true :=
  tape_question G c s x (fun _ => .allOf (I := Empty) Empty.elim) (fun _ => ∅)
    (fun _ => true) (fun _ => ⟨fun _ (j : Empty) => j.elim,fun _ => rfl⟩) _ _

theorem link_window (b : G.labels) (i : KeptRow (rowTests G c s x)) (l u : ℕ) :
    RealSat (tapeModel c s x) (linkWindow G b (rowsRadix G m i).1)
      (windowMarks l u (fun j => {(rowsRadix G m i).2 j})) Empty.elim ↔
      rowWindow (rowTests G c s x) (tapeNeighbor G c s x b i) l u = true := by
  unfold linkWindow
  apply tape_question
  intro j
  rw [anchored_at]
  unfold tapeNeighbor rowArray
  rw [tape_matrix,matrix_equal]
  exact inspect_cell G.desc c (tapeTable s x) (generatedLayout G) (rowsRadix G m)
    (.edge (rowsRadix G m i).1 (rowsRadix G m j).1 b) i j

end SparseFO
