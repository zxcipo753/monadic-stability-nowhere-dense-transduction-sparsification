module
public import SparseFO.MarkedHistory

@[expose] public section
open Filter Function Finset
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {K : Structures L} {P : Type}

/-- Only the unmarked language is required to have the component law.
All colors on the whole carrier can be chosen independently. -/
theorem joint_marking [∀ n, Countable (L n)] [Finite P]
    (history : ∀ (W : TrialStage → Type) [∀ s, Nonempty (W s)]
      (D : ∀ s, StructureOn L (W s)), (∀ s, K _ (D s)) →
      ∀ u : Ultrafilter TrialPlace, IndexLaw u → ComponentTheory (HistoryModel D u))
    (p : Bare (ColorLang L P) TwoRoles) :
    ∃ n, ∀ X D, K X D → ∀ m : P → Set X, ¬ Ladder (AtPair (Colored D m) p) n := by
  by_contra! fail
  have stages (s : TrialStage) : ∃ (X : Type) (_ : Nonempty X) (D : StructureOn L X)
      (_ : K X D) (m : P → Set X) (a b : Fin s.2 → X),
      ∀ i j, AtPair (Colored D m) p (a i) (b j) ↔ i ≤ j := by
    obtain ⟨X,D,g,m,a,b,t⟩ := fail (s.2+1)
    exact ⟨X,⟨a 0⟩,D,g,m,a ∘ Fin.castSucc,b ∘ Fin.castSucc,fun i j =>
      (t _ _).trans Fin.castSucc_le_castSucc_iff⟩
  choose W ne D mem m a b lad using stages
  let _ : ∀ s, Nonempty (W s) := ne
  obtain ⟨u,law⟩ := index_limit Unit Blocks
  exact colored_clash law m a b (history W D mem u law) p lad

theorem marked_bounds [∀ n, Countable (L n)]
    (history : ∀ (W : TrialStage → Type) [∀ s, Nonempty (W s)]
      (D : ∀ s, StructureOn L (W s)), (∀ s, K _ (D s)) →
      ∀ u : Ultrafilter TrialPlace, IndexLaw u → ComponentTheory (HistoryModel D u)) :
    SingletonBounds K := by
  intro P _ p
  obtain ⟨n,h⟩ := joint_marking history (AsPair p)
  refine ⟨n,?_⟩
  rintro X D g m ⟨a,b,t⟩
  exact h _ _ g (fun i => (m i : Set X)) ⟨fun i => a i 0,fun j => b j 0,
    fun i j => (as_pair D m p _ _).trans (t i j)⟩

theorem chart_marking [∀ n, Countable (L n)] (closed : LimitClosed K)
    (charts : ∀ X D, K X D → ChartModels D) : SingletonBounds K := by
  apply marked_bounds
  intro W ne D mem u _
  let _ : ∀ w : TrialPlace, Nonempty (FamilyAt W w) := fun w => ne w.stage
  apply chart_theory
  exact charts _ _ (closed (W := FamilyAt W)
    (fun w => D w.stage) (fun w => mem w.stage) u)

end SparseFO
