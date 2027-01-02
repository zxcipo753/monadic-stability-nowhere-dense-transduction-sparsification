module
public import SparseFO.GraphAssembly

@[expose] public section
open Function Finset
namespace SparseFO
open scoped Classical
noncomputable section
variable {n k m l Q : ℕ} {P I J : Type} {E : Fin n → Fin n → Prop} {g : BitStore}
    {S C T : Finset (Fin n)}

def graphTape (f : P ≃ Fin m) (p : GraphQuestion P k) (s : Simple E) (g : BitStore) :=
  tapeOf (fun i => (f i).val) (graphAssembly p s g)

theorem graph_tape (f : P ≃ Fin m) (p : GraphQuestion P k) (s : Simple E) (e : ShowsGraph g E) :
    graphTape f p s g = compileTape f p s := by rw [graphTape,graph_assembly p s e]; rfl

theorem array_answers (f : P ≃ Fin m) (p : GraphQuestion P k) (small : k ≤ 1)
    {K : ∀ X : Type, (X → X → Prop) → Prop} (nd : NowhereDense K) {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → ∀ s : Simple E,
      ∀ g, ShowsGraph g E →
      let t := graphTape f p s g
      ((storeTime p s g + installTape m t:ℕ):ℝ) ≤ C*((n:ℝ)+1)^(2+ε) ∧
      (consultTape m t:ℝ) ≤ C*((n:ℝ)+1)^(1+ε) ∧
      ∀ a u, answerAt (executeTape (t.map relocate) (storeMarks f a)) u = true ↔
        Sat (assignment E a) p u := by
  obtain ⟨A,a,t⟩ := matrix_time p small nd pos
  obtain ⟨B,b,u⟩ := bit_tables f p small nd pos
  refine ⟨A+B,by positivity,?_⟩
  intro n E h s g e
  rw [graph_tape f p s e]
  obtain ⟨j,k,y⟩ := u n E h s
  refine ⟨?_,k.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),y⟩
  rw [Nat.cast_add,add_mul]
  exact add_le_add (t _ _ h s _ (graph_stores p s e)) j

end
end SparseFO
