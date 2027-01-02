module
public import SparseFO.RowSeparation

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {X U V : Type} {s : RowLanguage L U V} {K : Structures L}

def AnswerSet (D : StructureOn L X) (S : Finset (RowQuery L)) (x : X) : Set ↥S :=
  {q | ∃ v : Fin q.val.1 → X, InBase ∅ v ∧
    Interp D (FinTest q.val.2) (Sum.elim v (Point x))}

theorem single_vector (D : StructureOn L X) (S : Finset (RowQuery L)) (x y : X)
    (h : AnswerSet D S x = AnswerSet D S y) : Matching D ∅ S x y := by
  intro q hq v hv
  have aux (z) : (⟨q,hq⟩ : ↥S) ∈ AnswerSet D S z ↔
      Interp D (FinTest q.2) (Sum.elim v (Point z)) := by
    constructor
    · rintro ⟨w,_,t⟩
      have eq : w = v := funext fun i => False.elim (hv i)
      exact eq ▸ t
    exact fun t => ⟨v,hv,t⟩
  rw [← aux,← aux,h]

theorem empty_section (s : RowLanguage L U V) (K : Structures L)
    (good : ∀ X D, K X D → SupportedFacts s D)
    (empty : ∀ X D, K X D → SectionSet s D = ∅)
    (nd : ∀ r, ∃ k, ∀ X D, K X D → ¬ CliqueMinor (AtPair D s.edge) r k)
    (p : Sentence U V Empty 2) :
    ∃ n, ∀ X D, K X D → ¬ Ladder (ProbeAt (RowFacts s D) p) n := by
  obtain ⟨S,l,_,h⟩ := row_separation s K good nd p
  let _ := Fintype.ofFinite (Set ↥S)
  let e := Fintype.equivFin (Set ↥S)
  refine ⟨(l-1)*Fintype.card (Set ↥S)+1,?_⟩
  rintro X D k ⟨x,y,t⟩
  apply Nat.not_succ_le_self _
  apply (h X D k).2 _ _ _ _ t (e ∘ AnswerSet D S ∘ x)
  intro i j eq
  rw [empty X D k]
  exact single_vector D S _ _ (e.injective eq)

end SparseFO
