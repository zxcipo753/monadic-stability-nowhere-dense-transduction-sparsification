module
public import SparseFO.PreparationTime

@[expose] public section
open Finset Function
namespace SparseFO
variable {k m : ℕ} {P : Type} {K : ∀ X : Type, (X → X → Prop) → Prop}

/-- One preprocessor for all simple graphs. Its output is an instruction
array up to the internal order of finite tables. Return the whole answer
row for each assignment. The proof and the cost analysis quantify over
every representative produced by the internal enumeration procedure. -/
theorem graph_preprocessing (f : P ≃ Fin m) (p : GraphQuestion P k) (small : k ≤ 1) :
    (∀ n (E : Fin n → Fin n → Prop) (s : Simple E) g (e : ShowsGraph g E) a u,
      readStoreAnswers e s f p small a u = true ↔ Sat (assignment E a) p u) ∧
    ∀ fee : ℕ → ℕ, NowhereDense K → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → ∀ s : Simple E,
      ∀ g, ShowsGraph g E → ∀ c : CodeOrders n g p,
      let t := objectCode n g f p c
      ((preparationTime fee s g p c + installTape m t:ℕ):ℝ) ≤ C*((n:ℝ)+1)^(2+ε) ∧
      (consultTape m t:ℝ) ≤ C*((n:ℝ)+1)^(1+ε) ∧
      ∀ a, let row := executeTape (t.map relocate) (storeMarks f a)
            ∀ u, answerAt row u = true ↔ Sat (assignment E a) p u := by
  refine ⟨fun _ _ s _ e => read_store_answers e s f p small,?_⟩
  intro fee nd ε pos
  obtain ⟨A,a,y⟩ := preparation_time p small fee nd pos
  obtain ⟨B,b,v⟩ := physical_price f p small nd pos
  refine ⟨A+B,by positivity,?_⟩
  intro n E h s g e c
  obtain ⟨i,j,w⟩ := v n E h s g e c
  refine ⟨?_,j.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),w⟩
  rw [Nat.cast_add,add_mul]
  exact add_le_add (y n E h s g e c) i

end SparseFO
