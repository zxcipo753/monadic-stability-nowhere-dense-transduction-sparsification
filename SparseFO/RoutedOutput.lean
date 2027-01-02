module
public import SparseFO.HitMatches
public import SparseFO.ChildTables

@[expose] public section
open Function Finset
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} (G : SchemeData L) [SchemeWiring G] {m : ℕ}
    (c : SymbolIndex L) (s : InputTape m) (x : Fin m) (q : RowBank G m) {B : ℝ}
    (t : Responds (tapeModel c s x) (rowQuestions G) q B)

def channelHits : HitFiles (rowTotal G m) (G.tags ⊕ G.marks) G.labels (L 0) where
  directory := (runDirectory G q).1
  colors u i := (runInk G q u i).1
  outgoing b i := (runLinks G q b i).1
  truth z := (runNull G x q z).1

include t in
theorem channel_order : HitOrder (rowTests G c s x) (channelHits G x q).directory := by
  have z := tape_directory G c s x
  rw [channelHits]
  dsimp only
  rw [(routed_directory G c s x t).1]
  exact ⟨z.1,z.2.1⟩

abbrev sourceRow (x : Fin m) := matrixIndex (rowsRadix G m) x

def physicalHost :=
  GraphHost (ReadBits (locatedBits (channelHits G x q) (sourceRow G x)))

def physicalPoint := hitPoint (channelHits G x q) (sourceRow G)

include t in
theorem routed_output : PortMatch (physicalHost G x q) (BuiltHost G.desc (tapeModel c s x))
    (physicalPoint G x q) (LocalPoint G.desc (tapeModel c s x)) Vertex.marker Vertex.marker := by
  have u := hit_match (channelHits G x q) (sourceRow G x) (channel_order G c s x q t)
    (sourceRow G) (radix_kept G c s x)
  exact compose_ports u (channels_match c s x G q (routed_table G c s x t))

variable [Fintype (L 0)] [Encodable (L 0)]

def routedFile (j : ℕ) :=
  outputHits (channelHits G x q) (sourceRow G x) (sourceRow G) (labelList G) (j+1)

theorem routed_file (j : ℕ) :
    ExactFile (physicalHost G x q) (j+1) (physicalPoint G x q) (routedFile G x q j) :=
  output_hits _ _ _ _ _ (label_list G)

end
end SparseFO
