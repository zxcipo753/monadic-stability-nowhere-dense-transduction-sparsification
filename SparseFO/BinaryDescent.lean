module
public import SparseFO.InstalledWindows

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} {T I A : Type}
  [Fintype I] [Encodable I] [Fintype A] [Encodable A]

theorem binary_descent (b : ∀ j, L j → j ≤ 2)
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
      job.eval code g 0 [] = (discoverRows W v).1 ∧
      scatterVisits (isolatePositions e z p) k + job.steps code g 0 ≤
        k*(1+n*(m+1+2))+(discoverRows W v).2*(10*consultTape k tape) := by
  obtain ⟨q,t⟩ := binary_question b R F
  refine ⟨q,?_⟩
  intro m n k Y inst e z D G p h s slice r color edge u w f c g a src d W v sat job code tape
  have eq : code.eval g = rowWindow W v := by
    funext i j
    apply Bool.eq_iff_iff.mpr
    exact (install_windows e z D G p h.1 s slice r color edge u w f q c src i j).trans
      ((t e z D G p h _).trans (sat i j))
  have x := descent_eval code g (probeHeight d) 0 []
  have y := descent_steps code g (probeHeight d) 0 _ (install_ticks e z p slice color edge f q c)
  rw [List.append_nil,eq] at x
  rw [eq] at y
  exact ⟨x,Nat.add_le_add (scatter_visits _ k) y⟩

end SparseFO
