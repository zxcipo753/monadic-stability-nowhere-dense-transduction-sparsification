module
public import SparseFO.RackBuffers
public import SparseFO.RackBits

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} [ShelfKeys L] {U T : Type} {m n k b : ℕ}

deriving instance DecidableEq for Cell

local instance : DecidableEq (L 0) := Encodable.decidableEqOfEncodable _

def readBuffered (σ : MaskDeck b) (D : InputFamily L (m+1))
    (H : Rack T m) [Fintype T] [Encodable T] : InputFamily (StepSymbol L T) (H.size+1) :=
  letI := extensionKeys L T
  letI := Encodable.decidableEqOfEncodable (SymbolSet (StepSymbol L T))
  let a := bufferedSlices D
  tabDependent (B := fun r : SymbolSet (StepSymbol L T) => RelationData (H.size+1) r.1)
    (childData (readMasks σ) a (Equiv.refl _) H.point H.ink H.link)

theorem read_buffered (σ : MaskDeck b) (D : InputFamily L (m+1))
    (H : Rack T m) [Fintype T] [Encodable T] : readBuffered σ D H = readChild σ D H := by
  simp only [readBuffered,tab_dependent,buffered_slices,readChild]

def startBuffered (D : InputFamily L (m+1)) (H : Rack T m) :
    RackView (SmallTags L T) (m+1) (H.size+1) :=
  let v := finSuccEquiv H.size
  let back := findSources H.point (Equiv.refl _)
  let a := bufferedSlices D
  ⟨edgeBits v H.link,staticMarks v a back H.ink H.link,
    v.symm ∘ (id ∘ Option.map H.point ∘ finSuccEquiv m)⟩

theorem start_buffered (D : InputFamily L (m+1)) (H : Rack T m) :
    startBuffered D H = initialView D H := by
  simp only [startBuffered,buffered_slices,initialView]

variable (G : SchemeData L) [SchemeWiring G]
local instance : DecidableEq G.marks := Encodable.decidableEqOfEncodable _
local instance : DecidableEq (SchemeColors G) := Encodable.decidableEqOfEncodable _

def cacheBits (q : RowBank G m) (x : Fin m) :=
  let f := channelHits G x q
  let a := locatedBits f (sourceRow G x)
  (⟨tabOnce a.marks,tabOnce a.edge,tabOnce a.truth⟩ :
    BitTables (G.tags ⊕ G.marks) G.labels (L 0) (SlotId f))

theorem cache_bits (q : RowBank G m) (x : Fin m) :
    cacheBits G q x = locatedBits (channelHits G x q) (sourceRow G x) := by
  simp only [cacheBits,tab_once]

def freezeRows (q : RowBank G m) (x : Fin m) : Rack (SchemeColors G) m :=
  let f := channelHits G x q
  let u := cacheBits G q x
  let e := portNumber G.labels f.directory.length
  bufferRack ⟨_,e .marker,e ∘ physicalPoint G x q,fun t i => MarkBit u t (e.symm i),
    fun i j => EdgeBit u (e.symm i) (e.symm j)⟩

theorem freeze_rows (q : RowBank G m) (x : Fin m) : freezeRows G q x = rackRows G x q := by
  simp only [freezeRows,buffer_rack,cache_bits,rackRows]

variable [Fintype U] [Encodable U] (a : Fits L (k+1))
    (R : GraphReader L T) (S : GraphReader (StepSymbol L T) U)
    (x : RackView U (m+1) n) (s : Simple x.adj)

def freezeView (layout : SliceLayout L) (i : ℕ) : RackOutput a (m+1) :=
  let F := UniversalSchedule a i
  letI := Encodable.decidableEqOfEncodable F.marks
  let p := rowFeed F R S layout
  let pages := tabOnce fun j => bindPage x s (windowNumbers U F) (p j).result
  let back := copyBack x.positions
  let q : RowBank F (m+1) := fun j M =>
    (pages j (copyColors x.colors back (fun u t => decide (t ∈ M u))),1)
  ⟨i+1,freezeRows F q 0⟩

theorem freeze_view (layout : SliceLayout L) (i : ℕ) :
    freezeView a R S x s layout i = emitView a R S x s layout i := by
  simp only [freezeView,tab_once,bind_page,freeze_rows,emitView,rowsView]

attribute [-instance] instDecidableEqCell

end SparseFO
