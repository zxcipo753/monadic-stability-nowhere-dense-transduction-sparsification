module
public import SparseFO.IntervalExecution

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} {T I A : Type}
  [Fintype I] [Encodable I] [Fintype A] [Encodable A]

theorem binary_execution (b : ∀ j, L j → j ≤ 2)
    (R : GraphReader L T) (F : RealFO L (WindowLabels I A) Empty) :
    ∃ q : GraphQuestion (SmallTags L T ⊕ WindowLabels I A) 0,
    ∀ {m n k : ℕ} {Y : Type} [DecidableEq Y]
    (e : Fin (m+1) ≃ Option (Fin m)) (z : Fin n ≃ Option Y)
    (D : StructureOn L (Fin (m+1))) (G : Facts T Unit Empty Y)
    (p : Fin m → Y), CorrectGraph G R (prefixReduct (pushModel e D)) p →
    Simple (G.binary ()) →
    ∀ slice : SliceBits L m, (∀ j u v, slice j u v = true ↔ pushModel e D j u v) →
    ∀ (color : T → Y → Bool) (edge : Y → Y → Bool),
    (∀ t y, color t y = true ↔ G.unary t y) → (∀ y t, edge y t = true ↔ G.binary () y t) →
    ∀ (f : SmallTags L T ⊕ WindowLabels I A ≃ Fin k)
    (c : CodeOrders n (edgeBits z edge) q) (g : BitStore) (a : A → Finset (Fin (m+1))),
    SourceMarks g a → ∀ (d : ℕ) (W : RowTests d) (v : Fin d → Bool),
    (∀ l u, RealSat D F (windowMarks l u a) Empty.elim ↔ rowWindow W v l u = true) →
      let job := descentCode (probeHeight d)
      let code := installWindows e z p slice color edge f q c
      let tape := writeObject n (edgeBits z edge) f q c
      let z₀ := visitRows job code g
      ReachesOutput (intervalStep code g) (.visit [(job,0)] []) z₀.1 z₀.2 ∧
      z₀.2 = (discoverRows W v).1 ∧
      scatterVisits (isolatePositions e z p) k + z₀.1 ≤
        k*(1+n*(m+1+2))+(discoverRows W v).2*(10*consultTape k tape)+1 := by
  obtain ⟨q,t⟩ := binary_descent b R F
  refine ⟨q,?_⟩
  intro m n k Y inst e z D G p h s slice r color edge u w f c g a src d W v sat job code tape z₀
  obtain ⟨eq,l⟩ := t e z D G p h s slice r color edge u w f c g a src d W v sat
  obtain ⟨tr,y,cost⟩ := visit_rows job code g
  refine ⟨tr,y.trans eq,?_⟩
  exact (Nat.add_le_add_left cost _).trans (by rw [← add_assoc]; exact Nat.add_le_add_right l _)

end SparseFO
