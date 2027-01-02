module
public import SparseFO.CallFamilies
public import SparseFO.BitRows

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} (G : SchemeData L) [SchemeWiring G] {m : ℕ}
    (c : SymbolIndex L) (s : InputTape m) (x : Fin m)

abbrev RowPalette (G : SchemeData L) := WindowLabels G.tags G.slots

abbrev RequestKind (G : SchemeData L) := OutputCell G ⊕ (Unit ⊕ G.labels × G.tags)

def pinnedQuestion (d : OutputCell G) : RealFO L (RowPalette G) Empty :=
  .ex (.conj (.allOf fun j : G.slots => .mark (.inr j) (.inl j))
      (.subst Empty.elim (Sum.elim Sum.inl Sum.inl) (CellTest G.desc d)))

def pinRow (i : RowId G m) : RowPalette G → Finset (Fin m) :=
  Sum.elim (fun _ => ∅) (fun a => {(rowsRadix G m i).2 a})

theorem pinned_row (d : OutputCell G) (i : RowId G m) :
    RealSat (tapeModel c s x) (pinnedQuestion G d) (pinRow G i) Empty.elim ↔
      rowArray G c s x d i i = true := by
  unfold rowArray
  rw [tape_matrix,matrix_equal]
  apply Iff.trans _ (inspect_cell G.desc c (tapeTable s x) (generatedLayout G) (rowsRadix G m) d i i).symm
  let f := (rowsRadix G m i).2
  have eq (v : G.slots → Fin m) :
      Sum.elim v (Empty.elim : Empty → Fin m) ∘
        (Sum.elim Sum.inl Sum.inl : G.slots ⊕ G.slots → G.slots ⊕ Empty) =
      Sum.elim v v := by funext j; cases j <;> rfl
  have e : pinRow G i ∘ Empty.elim = (Empty.elim : Empty → Finset (Fin m)) :=
    funext fun j => j.elim
  simp only [pinnedQuestion,RealSat,eq,e]
  change (∃ v, (∀ j, v j ∈ ({f j} : Finset (Fin m))) ∧
    Interp (tapeModel c s x) (CellTest G.desc d) (Sum.elim v v)) ↔ _
  simp only [mem_singleton,← funext_iff,exists_eq_left]
  rfl

def rowQuestions : RequestKind G → RealFO L (RowPalette G) Empty
  | .inl d => pinnedQuestion G d
  | .inr (.inl _) => pointWindow G
  | .inr (.inr (b,t)) => linkWindow G b t

abbrev RowBank (G : SchemeData L) (m : ℕ) := RequestKind G → Channel (RowPalette G) m

def runDirectory (r : RowBank G m) :=
  windowRun (fun i j => r (.inr (.inl ())) (windowMarks i j (fun _ => ∅)))
    (probeHeight (rowTotal G m)) 0

def runLinks (r : RowBank G m) (b : G.labels) (i : RowId G m) :=
  let a := rowsRadix G m i
  windowRun (fun l u => r (.inr (.inr (b,a.1))) (windowMarks l u (fun j => {a.2 j})))
    (probeHeight (rowTotal G m)) 0

def runInk (r : RowBank G m) (u : G.tags ⊕ G.marks) (i : RowId G m) :=
  r (.inl (.mark (rowsRadix G m i).1 u)) (pinRow G i)

def runNull (r : RowBank G m) (z : L 0) :=
  let i := matrixIndex (rowsRadix G m) x
  r (.inl (.truth z)) (pinRow G i)

end
end SparseFO
