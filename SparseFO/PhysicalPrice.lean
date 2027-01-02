module
public import SparseFO.PhysicalTables

@[expose] public section
open Finset Function
namespace SparseFO
variable {n k m : ℕ} {P : Type} {E : Fin n → Fin n → Prop} {g : BitStore}

theorem physical_price (f : P ≃ Fin m) (p : GraphQuestion P k) (small : k ≤ 1)
    {K : ∀ X : Type, (X → X → Prop) → Prop} (nd : NowhereDense K) {ε : ℝ} (e : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → ∀ _s : Simple E,
      ∀ g, ShowsGraph g E → ∀ c : CodeOrders n g p,
      let t := objectCode n g f p c
      (installTape m t:ℝ) ≤ C*((n:ℝ)+1)^(2+ε) ∧
      (consultTape m t:ℝ) ≤ C*((n:ℝ)+1)^(1+ε) ∧
      ∀ a b, answerAt (executeTape (t.map relocate) (storeMarks f a)) b = true ↔
        Sat (assignment E a) p b := by
  obtain ⟨A,a,h⟩ := question_mass p small nd (half_pos e)
  let B := 1536*A+(m+1:ℝ)
  have b : 0 ≤ B := by unfold B; positivity
  obtain ⟨D,d,w⟩ := directory_width_bound (half_pos e) b
  refine ⟨B*D,by positivity,?_⟩
  intro n E mem s g eq c t
  obtain ⟨r,u⟩ := tape_prices (indexedPanel n g p c) m (fun i => (f i).val) a (half_pos e) (by rw [(indexed_panel eq s p c).1]; exact h _ _ mem s)
  have g : (tapeWidth m t:ℝ) ≤ D*((n:ℝ)+1)^(ε/2) := w _ _ r
  refine ⟨?_,?_,object_answer eq s f p small c⟩
  · rw [installTape,Nat.cast_mul]
    have l : 16*(tapeSetup t+2)+(m+1)*(n+1) ≤ tapeCells m t := by unfold tapeCells; omega
    apply (mul_le_mul ((Nat.cast_le.mpr l).trans r) g (by positivity) (by positivity)).trans
    rw [mul_mul_mul_comm,← Real.rpow_add (by positivity),show (2:ℝ)+ε/2+ε/2 = 2+ε by ring]
  rw [consultTape,Nat.cast_mul]
  apply (mul_le_mul u g (by positivity) (by positivity)).trans
  rw [mul_mul_mul_comm,← Real.rpow_add (by positivity),show (1:ℝ)+ε/2+ε/2 = 1+ε by ring]

end SparseFO
