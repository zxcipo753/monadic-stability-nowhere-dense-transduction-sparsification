module
public import SparseFO.GuardHost

@[expose] public section
open Function Finset
namespace SparseFO


variable {L : ℕ → Type} {U : Type} {m : ℕ} [Finite (PositiveSymbols L)]
  (Q : ℕ → GraphQuestion (U ⊕ Empty) 0) (f : U ⊕ Empty ≃ Fin m)
  (work : ℕ → ℕ) (A : ℕ → SchemeData L)

theorem mounted_guard {K : ∀ X : Type, (X → X → Prop) → Prop}
    (nd : NowhereDense K) {ε : ℝ} (pos : 0 < ε) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Z W : Type) [Finite W]
      (D : StructureOn L Z) (G : Facts U Unit Empty W) (p : Z → W),
      K _ (G.binary ()) → Simple (G.binary ()) →
      ∀ i, i ≤ k → FirstPass A D i → ∀ n (v : Fin n ≃ W),
      let M := indexedMarks v (markedHost G p (Empty.elim : Empty → Finset Z))
      (∀ j, Sat (assignment (indexedEdge v G) M) (Q j) Fin.elim0 ↔ PassesAt A D j) →
      FinishesGuard Q f work (indexedEdge v G) M i (C*((Nat.card W:ℝ)+1)^(2+ε)) := by
  obtain ⟨C,c,run⟩ := guard_pass Q f work A (subgraph_sparse nd) pos k
  refine ⟨C,c,?_⟩
  intro Z W _ D G p mem s i le first n v M sat g hg u
  have h : SubgraphFamily K _ (indexedEdge v G) := ⟨_,_,v.toEmbedding,mem,fun _ _ a => a⟩
  have r : Simple (indexedEdge v G) := ⟨fun _ => s.1 _,fun _ _ => s.2 _ _⟩
  have eq : Nat.card W = n := (Nat.card_congr v.symm).trans (Nat.card_fin _)
  rw [eq]
  exact run n _ h r g hg M u Z D i le first sat

end SparseFO
