module
public import SparseFO.PortBijection
public import SparseFO.OrderedInputs

@[expose] public section
open Function Finset
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} {X Y W U B N J T : Type} {n m k : ℕ}

variable {G : SchemeData L} [SchemeWiring G] [DecidableEq X] (c : SymbolIndex L)
    (H : FiniteTable X) (a : CandidateOrder G.tags G.slots X n)

def MatrixMatch (M : OutputMatrix G n) :=
  ∃ h : ∀ x, FirstRow (matrixRows a M) (matrixIndex a x) = true,
    PortMatch (GraphHost (ReadBits (matrixBits H a M))) (BuiltHost G.desc (SuppliedData c H))
      (fun x => Vertex.base ⟨matrixIndex a x,h x⟩) (LocalPoint G.desc (SuppliedData c H))
      Vertex.marker Vertex.marker

theorem matrix_match (l : LayoutCode G.slots) :
    MatrixMatch c H a (generatedMatrix c H l a) := by
  rw [matrix_equal]
  let f := ToNode G.desc c H l a
  have b : Bijective f := row_bijection (scan_rows G.desc c H l a)
  let g := MapPorts (B := G.labels) f
  have u : Bijective g := ⟨lift_inj b.1,lift_onto b.2⟩
  refine ⟨real_row_first G.desc c H l a,Equiv.ofBijective g u,rfl,?_,?_,?_⟩
  · intro x
    exact congrArg Vertex.base (designated_row G.desc c H l a x)
  · exact lift_colors (packed_marks G.desc c H l a) (packed_bits G.desc c H l a)
  exact lift_edge b.1 (packed_edges G.desc c H l a)

variable (s : InputTape m) (x : Fin m)

theorem port_match (G : SchemeData L) [SchemeWiring G] :
    PortMatch (portHost G c s x) (BuiltHost G.desc (tapeModel c s x))
      (portPoint G c s x) (LocalPoint G.desc (tapeModel c s x)) Vertex.marker Vertex.marker := by
  have h : MatrixMatch c (tapeTable s x) (rowsRadix G m) (rowArray G c s x) := by
    rw [rowArray,tape_matrix]
    exact matrix_match _ _ _ _
  obtain ⟨_,t⟩ := h
  exact t

theorem channels_match (G : SchemeData L) [SchemeWiring G] (q : RowBank G m)
    (h : channelTable G c s x q = storedTable G c s x) :
    PortMatch (GraphHost (ReadBits (channelTable G c s x q))) (BuiltHost G.desc (tapeModel c s x))
      (portPoint G c s x) (LocalPoint G.desc (tapeModel c s x)) Vertex.marker Vertex.marker := by
  rw [h]
  exact port_match _ _ _ _

end
end SparseFO
