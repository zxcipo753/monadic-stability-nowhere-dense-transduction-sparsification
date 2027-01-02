module
public import SparseFO.IndexedTime

@[expose] public section
open Function Finset
namespace SparseFO
variable {k m : ℕ} {P : Type}

/-- The preprocessor takes a numbered finite vocabulary, a fixed question
and the unmarked graph array. The class, slack and allowance for fixed
formula computations occur only in the estimates. The assembly result
and the bounds hold for every ordering of the internal finite binders. -/
theorem graph_evaluation (f : P ≃ Fin m) (p : GraphQuestion P k) (small : k ≤ 1) :
    (∀ n (E : Fin n → Fin n → Prop) (s : Simple E) g (e : ShowsGraph g E) a u,
      allAnswers e s f p small a u = true ↔ Sat (assignment E a) p u) ∧
    ∀ (K : ∀ X : Type, (X → X → Prop) → Prop), NowhereDense K →
    ∀ (ε : ℝ), 0 < ε → ∀ fee : ℕ → ℕ,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → Simple E →
      ∀ g, ShowsGraph g E → ∀ c : CodeOrders n g p,
      let t := writeObject n g f p c
      let y := indexedPanel n g p c
      ReachesOutput assembleStep ([.visit (fun i => (f i).val) y],[]) (assemblyMoves y+1) t ∧
      ((setupTime fee n g f p c + installTape m t:ℕ):ℝ) ≤ C*((n:ℝ)+1)^(2+ε) ∧
      (consultTape m t:ℝ) ≤ C*((n:ℝ)+1)^(1+ε) ∧
      ∀ a, let row := executeTape (t.map relocate) (storeMarks f a)
            ∀ u, answerAt row u = true ↔ Sat (assignment E a) p u := by
  refine ⟨fun _ _ s _ e => all_answers e s f p small,?_⟩
  intro K nd ε pos fee
  obtain ⟨A,a,y⟩ := setup_time f p small fee nd pos
  obtain ⟨B,b,v⟩ := physical_price f p small nd pos
  refine ⟨A+B,by positivity,?_⟩
  intro n E h s g e c
  rw [write_object]
  obtain ⟨i,j,w⟩ := v n E h s g e c
  refine ⟨assembly_execution _ _,?_,j.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),w⟩
  rw [Nat.cast_add,add_mul]
  exact add_le_add (y n E h s g e c) i

end SparseFO
