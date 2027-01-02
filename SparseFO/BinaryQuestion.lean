module
public import SparseFO.IsolatePorts

@[expose] public section
open Function Finset
namespace SparseFO
variable {m n k : ℕ} {L : ℕ → Type} {T X Y I A : Type}

theorem binary_question (b : ∀ j, L j → j ≤ 2)
    (R : GraphReader L T) (F : RealFO L (WindowLabels I A) Empty) :
    ∃ q : GraphQuestion (SmallTags L T ⊕ WindowLabels I A) 0,
      ∀ {m n : ℕ} {X Y : Type} (e : Fin m ≃ Option X) (z : Fin n ≃ Option Y)
      (D : StructureOn L (Fin m)) (G : Facts T Unit Empty Y) (p : X → Y),
      CorrectGraph G R (prefixReduct (pushModel e D)) p →
      ∀ M, let H := smallGraph (pushModel e D) G p
           let a := scatterMarks (indexedMarks z H) (isolatePositions e z p) M
           Sat (assignment (indexedEdge z H) a) q Fin.elim0 ↔ RealSat D F M Empty.elim := by
  obtain ⟨q,t⟩ := decoded_sentence (smallReader L T) (stepFormula R F)
  refine ⟨q,?_⟩
  intro m n X Y e z D G p r M H a
  have u := indexed_truth z (smallInputs (pushModel e D) G p (pushMarks e M)) q Fin.elim0
  rw [show z ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → Option Y) from funext fun i => i.elim0] at u
  dsimp only [a,H]
  rw [scatter_small]
  exact u.trans ((t (binary_step b _ G p) _).trans
    ((step_sentence (pushModel e D) G p R r F _).trans (push_empty e D F M)))

end SparseFO
