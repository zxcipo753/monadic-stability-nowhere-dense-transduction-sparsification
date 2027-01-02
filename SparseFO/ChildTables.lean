module
public import SparseFO.TransportSlices
public import SparseFO.VisitChildren

@[expose] public section
open Function Finset
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} {X Y W U B N J T : Type} {n m k : ℕ}

variable {G : SchemeData L} [SchemeWiring G] (c : SymbolIndex L) (s : InputTape m) (x : Fin m)

theorem match_input (D : StructureOn L (Fin m)) (h : tapeModel c s x = D)
    (q : RowBank G m) (a : channelTable G c s x q = storedTable G c s x) :
    PortMatch (GraphHost (ReadBits (channelTable G c s x q))) (BuiltHost G.desc D)
      (portPoint G c s x) (LocalPoint G.desc D) Vertex.marker Vertex.marker := by
  subst D
  exact channels_match _ _ _ _ _ a

variable (S : ℕ → SchemeData L) (j : ℕ) [SchemeWiring (S j)] (hi : j ≤ k)
    (R : InputFamily L n) (i : Fin n)

def handoffIndex {j k : ℕ} (hi : j ≤ k) : Fin (k+2) := ⟨j+1,Nat.succ_le_succ (Nat.succ_le_succ hi)⟩

def nextGraph (s : InputTape m) (x : Fin m) (q : RowBank (S j) m) :=
  FlagHost (S := fun t : Fin (k+2) => SchemeColors (WithEmpty S t)) (handoffIndex hi)
    (GraphHost (ReadBits (channelTable (S j) c s x q))) Vertex.marker

def SendsChild (s : InputTape i.val) (x : Fin i.val) (q : RowBank (S j) i.val) :=
  let z := handoffIndex hi
  let _ : Finite (oldVertices S R i z) := finite_host _ _
  let t := portPoint (S j) c s x
  let f := LocalPoint (S j).desc (prefixReduct (extensionData R i))
  let r := Finite.equivFin (Option (oldVertices S R i z))
  ∃ e : Option (Vertex (S j).labels (KeptRow (rowTests (S j) c s x))) ≃
      Fin (childCard S R i z), e none = r none ∧ (∀ a, e (some (t a)) = r (some (f a))) ∧
    inputFamily (childInput S R i z) =
      pushModel e (stepModel (extensionData R i) (nextGraph c S j hi s x q) t)

theorem sends_child (s : InputTape i.val) (x : Fin i.val) (q : RowBank (S j) i.val)
    (h : tapeModel c s x = prefixReduct (extensionData R i))
    (a : channelTable (S j) c s x q = storedTable (S j) c s x) :
    SendsChild c S j hi R i s x q := by
  let z := handoffIndex hi
  let _ : Finite (oldVertices S R i z) := finite_host _ _
  have u := flag_match (A := fun t : Fin (k+2) => SchemeColors (WithEmpty S t)) z
    (match_input c s x _ h q a)
  exact match_numbering (W := oldVertices S R i z) u (extensionData R i)

end
end SparseFO
