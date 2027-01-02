module
public import SparseFO.BinaryQuestion

@[expose] public section
open Function Finset
namespace SparseFO
variable {m n k d : ℕ} {L : ℕ → Type} {T Y I A : Type} [DecidableEq Y]
  [Fintype I] [Encodable I] [Fintype A] [Encodable A]

def installWindows (e : Fin (m+1) ≃ Option (Fin m)) (z : Fin n ≃ Option Y)
    (p : Fin m → Y) (slice : SliceBits L m) (color : T → Y → Bool) (edge : Y → Y → Bool)
    (f : SmallTags L T ⊕ WindowLabels I A ≃ Fin k)
    (q : GraphQuestion (SmallTags L T ⊕ WindowLabels I A) 0)
    (c : CodeOrders n (edgeBits z edge) q) : WindowCode n :=
  let marks := staticMarks z slice (findSource p) color edge
  let paint := printCopies f (scatterPin marks (isolatePositions e z p))
  ⟨paint,(writeObject n (edgeBits z edge) f q c).map relocate⟩

theorem install_windows (e : Fin (m+1) ≃ Option (Fin m)) (z : Fin n ≃ Option Y)
    (D : StructureOn L (Fin (m+1))) (G : Facts T Unit Empty Y)
    (p : Fin m → Y) (inj : Injective p) (s : Simple (G.binary ()))
    (slice : SliceBits L m) (r : ∀ j u v, slice j u v = true ↔ pushModel e D j u v)
    (color : T → Y → Bool) (edge : Y → Y → Bool)
    (u : ∀ t y, color t y = true ↔ G.unary t y) (w : ∀ y t, edge y t = true ↔ G.binary () y t)
    (f : SmallTags L T ⊕ WindowLabels I A ≃ Fin k)
    (q : GraphQuestion (SmallTags L T ⊕ WindowLabels I A) 0)
    (c : CodeOrders n (edgeBits z edge) q)
    {g : BitStore} {a : A → Finset (Fin (m+1))} (h : SourceMarks g a) (l v : ℕ) :
    let H := smallGraph (pushModel e D) G p
    let J := scatterMarks (indexedMarks z H) (isolatePositions e z p) (windowMarks l v a)
    (installWindows e z p slice color edge f q c).eval g l v = true ↔
      Sat (assignment (indexedEdge z H) J) q Fin.elim0 := by
  intro H J
  have t := isolate_simple s
  have simpE : Simple (indexedEdge z H) := ⟨fun _ => t.1 _,fun _ _ => t.2 _ _⟩
  have bits : ShowsGraph (edgeBits z edge) (indexedEdge z H) := edge_bits z (G := G) edge w
  dsimp only [installWindows,WindowCode.eval]
  rw [static_marks z slice _ r G p _ (find_source inj) color edge u w,
    scatter_program f _ (isolate_positions e z inj) h]
  exact answer_stored bits simpE f q (by decide) c J Fin.elim0

theorem install_ticks (e : Fin (m+1) ≃ Option (Fin m)) (z : Fin n ≃ Option Y)
    (p : Fin m → Y) (slice : SliceBits L m) (color : T → Y → Bool) (edge : Y → Y → Bool)
    (f : SmallTags L T ⊕ WindowLabels I A ≃ Fin k)
    (q : GraphQuestion (SmallTags L T ⊕ WindowLabels I A) 0)
    (c : CodeOrders n (edgeBits z edge) q) (l v : ℕ) :
    8+(installWindows e z p slice color edge f q c).steps l v ≤
      10*consultTape k (writeObject n (edgeBits z edge) f q c) :=
  window_ticks f (scatterPin (staticMarks z slice (findSource p) color edge)
    (isolatePositions e z p)) _ _ _

end SparseFO
