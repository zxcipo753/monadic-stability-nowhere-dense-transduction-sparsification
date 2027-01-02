module
public import SparseFO.StabilityEquivalence

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {J : ℕ → Type}

/-- The first condition in the order theorem, using the original
definition by transductions rather than an assumption on formulas. -/
def StableReductCover (H : Structures J) :=
  ∃ (L : ℕ → Type) (_ : Finite (Σ n, L n)) (A : TreeFamily L),
    (∀ X D O, A X D O → Finite X ∧ ForestOrder O) ∧
    HalfStable (PlainFamily A) ∧ MonadicallyDependent (JointFamily A) ∧
    ∃ (c : ℕ) (_ : 0 < c) (P : Type) (_ : Finite P) (T : CopyScheme (LineLang L) J P c),
      ContainsCopy T (JointFamily A) H

theorem stable_cover_form (H : Structures J) : StableReductCover H ↔ StableOrderCover H := by
  constructor
  · rintro ⟨L,s,A,t,b,d,r⟩
    exact ⟨L,s,A,t,(half_iff_singletons (by
      rintro X D ⟨O,m⟩
      exact (t X D O m).1)).mp b,d,r⟩
  rintro ⟨L,s,A,t,b,d,r⟩
  exact ⟨L,s,A,t,bounds_to_half b,d,r⟩

/-- Theorem D with the half-graph and joint-dependence definitions. -/
theorem reduct_equivalence (H : Structures J) :
    (StableReductCover H ↔ SparseOrderCover H) ∧
    (SparseOrderCover H ↔ MatchingOrderCover H) ∧
    (MatchingOrderCover H ↔ StableReductCover H) := by
  rw [stable_cover_form]
  exact changing_the_reduct H

theorem transduction_encoder [Fintype (PositiveSymbols J)] [Encodable (Σ n, J n)]
    [Encodable (PositiveSymbols J)] [Finite (J 0)] {w : ℕ} (a : Fits J w) {K : Structures J}
    (fin : ∀ X D, K X D → Finite X) (low : HalfStable K) :
    ∃ k, CommonDecoder (UniversalSchedule a) k K :=
  stable_encoder a (half_to_bounds fin low)

end
end SparseFO
