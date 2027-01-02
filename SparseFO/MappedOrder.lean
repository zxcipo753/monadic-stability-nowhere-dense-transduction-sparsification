module
public import SparseFO.CoverComputation

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {X Y : Type} (e : X ≃ Y)

theorem mapped_place (x y : X) (l : List X) :
    (PlaceBefore x y l).map e = PlaceBefore (e x) (e y) (l.map e) := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    by_cases h : y = z <;> simp [PlaceBefore,h,ih]

variable [Fintype X] [Fintype Y] {R : X → X → Prop} {G : Y → Y → Prop}
    (g : ∀ i j, R i j ↔ G (e i) (e j))

include g

theorem mapped_fee (w : X → ℕ) (x y : X) :
    Fee R w (x,y) = Fee G (w ∘ e.symm) (e x,e y) := by
  apply Fintype.sum_equiv e
  intro z
  simp [Disagrees,g]

omit [Fintype X] [Fintype Y] in
theorem mapped_weights (w : X → ℕ) (x y : X) :
    DoubleWeight R w (x,y) ∘ e.symm = DoubleWeight G (w ∘ e.symm) (e x,e y) := by
  funext z
  obtain ⟨i,rfl⟩ := e.surjective z
  simp [DoubleWeight,Disagrees,g]

theorem mapped_order {U : Finset X} {w : X → ℕ} {l : List X} (t : GreedyList R U w l) :
    GreedyList G (U.map e.toEmbedding) (w ∘ e.symm) (l.map e) := by
  induction t with
  | stop U w b =>
    rcases Nat.eq_zero_or_pos U.card with h|h
    · rw [card_eq_zero.mp h,map_empty,toList_empty,List.map_nil]
      simpa using GreedyList.stop (R := G) ∅ (w ∘ e.symm) (by simp)
    obtain ⟨x,rfl⟩ := card_eq_one.mp (show U.card = 1 by omega)
    simpa using GreedyList.stop (R := G) {e x} (w ∘ e.symm) (by simp)
  | @next U w a u best l _ ih =>
    obtain ⟨x,y⟩ := a
    rw [mapped_place]
    apply GreedyList.next (e x,e y)
    · simpa [mem_offDiag] using u
    · rintro ⟨j,k⟩ h
      obtain ⟨a,rfl⟩ := e.surjective j
      obtain ⟨b,rfl⟩ := e.surjective k
      rw [← mapped_fee e g,← mapped_fee e g]
      exact best _ (by simpa [mem_offDiag] using h)
    rw [mapped_weights e g] at ih
    have z : (U.erase x).map e.toEmbedding = (U.map e.toEmbedding).erase (e x) := by
      ext j
      obtain ⟨b,rfl⟩ := e.surjective j
      simp
    rw [z] at ih
    exact ih

end
end SparseFO
