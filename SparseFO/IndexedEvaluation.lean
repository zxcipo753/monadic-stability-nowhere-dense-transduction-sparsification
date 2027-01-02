module
public import SparseFO.TableQuestions

@[expose] public section
open Function Finset
namespace SparseFO
noncomputable section
variable {P : Type} {k : ℕ}

/-- Indexed charges include the induced adjacency and ball tables, the
balanced ordering costs, the static directory and truth table writes,
and the branch of the array computation selected by each assignment.
Producing the abstract program itself is separate. -/
theorem indexed_evaluation (p : GraphQuestion P k) (small : k ≤ 1) :
    ∃ (Q : ℕ) (g : Installed P Q),
      (∀ n E s, FitsRows (g n E s) univ true) ∧
      (∀ n (E : Fin n → Fin n → Prop) (s : Simple E) a w,
        (writeQuestion p (g n E s)).out a w = true ↔ Sat (assignment E a) p w) ∧
      ∀ K, NowhereDense K → ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → ∀ s : Simple E,
          let H := FreshRun E (3*Radius Q) univ
          let W := orderedVolume s (Radius Q) n H
          let b := writeQuestion p (g n E s)
          (∃ v, AccessTree s (Radius Q) H W v ∧
            (indexedCharge n (v+b.writes):ℝ) ≤ C*((n:ℝ)+1)^(2+ε)) ∧
          ∀ a, (indexedCharge n (answerSteps (g n E s) a):ℝ) ≤ C*((n:ℝ)+1)^(1+ε) := by
  obtain ⟨Q,F,g,c,t,h⟩ := graph_answers p small
  refine ⟨Q,g,fun n E s => (h n E s).1,fun n E s a w => ?_,?_⟩
  · rw [question_read]
    exact (h n E s).2 a w
  intro K nd ε pos
  obtain ⟨D,d,r⟩ := uniform_work t nd (half_pos pos)
  obtain ⟨B,b,w⟩ := preprocessing_access nd (Radius Q) (half_pos pos)
  have log : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let T := 1/(ε/2*Real.log 2)+1
  refine ⟨max ((B+(8*D+1))*T) ((3*D+1)*T),by unfold T; positivity,?_⟩
  intro n E mem s H W a
  obtain ⟨v,j⟩ := access_tree (ordered_volume s H n (by simp))
  have f := (h n E s).1
  have u := r n E mem s
  have l := add_le_add (w _ _ mem s W v j) (question_space (half_pos pos) p f u)
  rw [← add_mul,← Nat.cast_add] at l
  refine ⟨⟨v,j,(index_slack pos l).trans (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (by positivity))⟩,fun z => ?_⟩
  exact (index_slack pos (array_linear (half_pos pos) f u z)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end
end SparseFO
