module
public import SparseFO.StaticPalette

@[expose] public section
open Function Finset
namespace SparseFO
variable {m n k : ℕ} {L : ℕ → Type} {T X Y I A : Type}

def isolatePositions (e : Fin m ≃ Option X) (z : Fin n ≃ Option Y) (p : X → Y) :=
  z.symm ∘ Option.map p ∘ e

theorem isolate_positions (e : Fin m ≃ Option X) (z : Fin n ≃ Option Y) {p : X → Y}
    (h : Injective p) : Injective (isolatePositions e z p) :=
  z.symm.injective.comp ((step_inj h).comp e.injective)

theorem scatter_small (e : Fin m ≃ Option X) (z : Fin n ≃ Option Y)
    (G : Facts T Unit Empty Y) (D : StructureOn L (Option X)) (p : X → Y)
    (M : WindowLabels I A → Finset (Fin m)) :
    scatterMarks (indexedMarks z (smallGraph D G p)) (isolatePositions e z p) M =
      indexedMarks z (smallInputs D G p (pushMarks e M)) := by
  funext j i
  apply Bool.eq_iff_iff.mpr
  cases j with
  | inl j =>
    simp only [scatterMarks,indexedMarks,decide_eq_true_eq]
    rfl
  | inr j =>
    simp only [scatterMarks,indexedMarks,decide_eq_true_eq,mem_image]
    change _ ↔ ∃ x ∈ stepMarks p (pushMarks e M) j, x = z i
    simp [isolatePositions,stepMarks,pushMarks,Equiv.symm_apply_eq]
    constructor
    · rintro ⟨x,m,t⟩
      exact ⟨e x,by simpa,t⟩
    rintro ⟨a,m,t⟩
    exact ⟨e.symm a,m,by simpa⟩

end SparseFO
