module
public import SparseFO.OperatedRows

@[expose] public section
open Function Finset
namespace SparseFO
variable {n m : ℕ} {L : ℕ → Type} (G : SchemeData L) [SchemeWiring G]
    (c : SymbolIndex L) (s : InputTape m) (x : Fin m) (bank : RequestKind G → WindowCode n)
    (a : AnswersWindows G bank (tapeModel c s x))
    (q : RowBank G m) {B : ℝ} (h : Responds (tapeModel c s x) (rowQuestions G) q B)

def originRow (x : Fin m) := (rowsRadix G m).symm (G.desc.book.real,fun _ => x)

def operatedHost := GraphHost (ReadBits (locatedBits (operatedHits G x bank) (originRow G x)))
def operatedPoint := hitPoint (operatedHits G x bank) (originRow G)

include a h in
theorem operated_output : PortMatch (operatedHost G x bank) (BuiltHost G.desc (tapeModel c s x))
    (operatedPoint G x bank) (LocalPoint G.desc (tapeModel c s x)) Vertex.marker Vertex.marker := by
  unfold operatedHost operatedPoint
  rw [operated_hits G c s x bank a q h]
  exact routed_output G c s x q h

variable [Fintype (L 0)] [Encodable (L 0)]

def operatedFile (j : ℕ) :=
  outputHits (operatedHits G x bank) (originRow G x) (originRow G) (labelList G) (j+1)

theorem operated_file (j : ℕ) :
    ExactFile (operatedHost G x bank) (j+1) (operatedPoint G x bank) (operatedFile G x bank j) :=
  output_hits _ _ _ _ _ (label_list G)

end SparseFO
