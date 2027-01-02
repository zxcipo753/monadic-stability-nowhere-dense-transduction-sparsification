module
public import SparseFO.OracleCertificate
public import SparseFO.PackedRun

@[expose] public section
open Function Encodable
namespace SparseFO
variable {L : ℕ → Type} {G : SchemeData L} [SchemeWiring G] {X : Type} [DecidableEq X]
    {n : ℕ} (c : SymbolIndex L) (H : FiniteTable X) (l : LayoutCode G.slots)
    (e : CandidateOrder G.tags G.slots X n)

/-- A rectangular Boolean array before deleting duplicate representatives. -/
abbrev OutputMatrix (G : SchemeData L) (n : ℕ) :=
  Cell G.tags G.marks G.labels (L 0) → Fin n → Fin n → Bool

def generatedMatrix : OutputMatrix G n :=
  fun z i j => (InspectCell H l (generatedCells c G l) e z i j).1

def matrixRows (M : OutputMatrix G n) : RowTests n where
  live i := M (.live (e i).1) i i
  same i j := M (.same (e i).1 (e j).1) i j

def matrixBits (M : OutputMatrix G n) :
    BitTables (G.tags ⊕ G.marks) G.labels (L 0) (KeptRow (matrixRows e M)) where
  marks u i := M (.mark (e i).1 u) i i
  edge b i j := M (.edge (e i).1 (e j).1 b) i j
  truth r := M (.truth r) (e.symm (G.desc.book.real,fun _ => H.point))
    (e.symm (G.desc.book.real,fun _ => H.point))

noncomputable def referenceMatrix : OutputMatrix G n :=
  fun z i j => (InspectCell H l (RenderCode G.desc c l) e z i j).1

theorem matrix_equal : generatedMatrix c H l e = referenceMatrix c H l e :=
  funext fun z => funext fun i => funext fun j => generated_cell c H l e z i j

def matrixIndex (x : X) := e.symm (G.desc.book.real,fun _ => x)

def validMatrix (M : OutputMatrix G n) (r b : ℕ) :=
  ∃ h : ∀ x, FirstRow (matrixRows e M) (matrixIndex e x) = true,
    let F := GraphHost (ReadBits (matrixBits H e M))
    CorrectGraph F (LocalReader G.desc) (SuppliedData c H)
      (fun x => Vertex.base ⟨matrixIndex e x,h x⟩) ∧
    Simple (F.binary ()) ∧ ¬ CliqueMinor (F.binary ()) r b

theorem generated_valid {r b : ℕ} (pass : Passing G.desc (SuppliedData c H))
    (ban : ¬ CliqueMinor ((BuiltHost G.desc (SuppliedData c H)).binary ()) r b) :
    validMatrix c H e (generatedMatrix c H l e) r b := by
  rw [matrix_equal]
  exact ⟨real_row_first G.desc c H l e,packed_correct G.desc c H l e pass,
    graph_simple _,packed_exclusion G.desc c H l e ban⟩

def indexedCandidates (G : SchemeData L) [SchemeWiring G] (m : ℕ) :
    Σ n, CandidateOrder G.tags G.slots (Fin m) n :=
  letI : DecidableEq G.slots := Encodable.decidableEqOfEncodable _
  ⟨_,fintypeEquivFin.symm⟩

end SparseFO
