module
public import SparseFO.MeasuredChannels

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (L 0)] [Encodable (L 0)] {T : Type}
    (G : SchemeData L) [SchemeWiring G]

theorem binary_file_host (b : ∀ j, L j → j ≤ 2) (R : GraphReader L T) :
    ∃ q : RequestKind G → GraphQuestion (SmallTags L T ⊕ RowPalette G) 0,
    ∀ {m n k : ℕ} {Y : Type} [DecidableEq Y]
    (e : Fin (m+1) ≃ Option (Fin m)) (z : Fin n ≃ Option Y)
    (c : SymbolIndex L) (s : InputTape (m+1)) (x : Fin (m+1))
    (H : Facts T Unit Empty Y) (p : Fin m → Y),
    CorrectGraph H R (prefixReduct (pushModel e (tapeModel c s x))) p →
    Simple (H.binary ()) →
    ∀ slice : SliceBits L m, (∀ j u v, slice j u v = true ↔ pushModel e (tapeModel c s x) j u v) →
    ∀ (color : T → Y → Bool) (edge : Y → Y → Bool),
    (∀ t y, color t y = true ↔ H.unary t y) → (∀ y t, edge y t = true ↔ H.binary () y t) →
    ∀ (f : SmallTags L T ⊕ RowPalette G ≃ Fin k) (o : ∀ j, CodeOrders n (edgeBits z edge) (q j)),
      let bank := fun j => installWindows e z p slice color edge f (q j) (o j)
      AnswersWindows G bank (tapeModel c s x) ∧
      PortMatch (operatedHost G x bank) (BuiltHost G.desc (tapeModel c s x))
        (operatedPoint G x bank) (LocalPoint G.desc (tapeModel c s x)) Vertex.marker Vertex.marker ∧
      ∀ j, ExactFile (operatedHost G x bank) (j+1) (operatedPoint G x bank) (operatedFile G x bank j) := by
  choose q sat using fun j => binary_question b R (rowQuestions G j)
  refine ⟨q,?_⟩
  intro m n k Y inst e z c s x H p h u slice r color edge a w f o bank
  let D := tapeModel c s x
  have ok : AnswersWindows G bank D := by
    intro j M l v
    exact (install_windows e z D H p h.1 u slice r color edge a w f (q j) (o j)
      (source_rows M) l v).trans (sat j e z D H p h _)
  let J := smallGraph (pushModel e D) H p
  let E := indexedEdge z J
  have t := isolate_simple u
  have simple : Simple E := ⟨fun _ => t.1 _,fun _ _ => t.2 _ _⟩
  have bits : ShowsGraph (edgeBits z edge) E := edge_bits z (G := H) edge w
  obtain ⟨v,_,g⟩ := measured_channels G D E simple _ bits f q o
    (scatterMarks (indexedMarks z J) (isolatePositions e z p)) (fun j => sat j e z D H p h)
  exact ⟨ok,operated_output G c s x bank ok v g,operated_file G x bank⟩

end SparseFO
