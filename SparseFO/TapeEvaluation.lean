module
public import SparseFO.TapePrice

@[expose] public section
open Function Finset
namespace SparseFO
variable {n k m : ℕ} {P D R : Type}

def storeMarks (f : P ≃ Fin m) (a : MarkInput n P) : BitStore :=
  ((List.finRange m).map fun i => ((List.finRange n).map (a (f.symm i))).toArray).toArray

theorem marks_project (f : P ≃ Fin m) (a : MarkInput n P) :
    projectsRows (storeMarks f a) (fun j => (f j).val) (externalRows a) := by
  intro i j
  have e := range_projects (fun i : Fin m => ((List.finRange n).map (a (f.symm i))).toArray) (f i) j
  unfold storeMarks
  simp only [e,Equiv.symm_apply_apply,rowRead,List.getElem?_toArray,externalRows]
  split
  next h => simp [h]
  next h => simp [h]

variable {E : Fin n → Fin n → Prop}

noncomputable def compileTape (f : P ≃ Fin m) (p : GraphQuestion P k) (s : Simple E) :=
  tapeOf (fun i => (f i).val) (questionPanel p s)

theorem marked_tape (f : P ≃ Fin m) (p : GraphQuestion P k) (small : k ≤ 1)
    (s : Simple E) (a : MarkInput n P) (b : Fin k → Fin n) :
    answerAt (executeTape ((compileTape f p s).map relocate) (storeMarks f a)) b = true ↔
      Sat (assignment E a) p b := by
  rw [compileTape,tape_answer _ _ _ _ (marks_project f a)]
  exact panel_answers p small s a b

theorem bit_tables (f : P ≃ Fin m) (p : GraphQuestion P k) (small : k ≤ 1)
    {K : ∀ X : Type, (X → X → Prop) → Prop} (nd : NowhereDense K) {ε : ℝ} (e : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → ∀ s : Simple E,
      let t := compileTape f p s
      (installTape m t:ℝ) ≤ C*((n:ℝ)+1)^(2+ε) ∧
      (consultTape m t:ℝ) ≤ C*((n:ℝ)+1)^(1+ε) ∧
      ∀ a b, answerAt (executeTape (t.map relocate) (storeMarks f a)) b = true ↔
        Sat (assignment E a) p b := by
  obtain ⟨A,a,h⟩ := question_mass p small nd (half_pos e)
  let B := 1536*A+(m+1:ℝ)
  have b : 0 ≤ B := by unfold B; positivity
  obtain ⟨D,d,w⟩ := directory_width_bound (half_pos e) b
  refine ⟨B*D,by positivity,?_⟩
  intro n E mem s t
  obtain ⟨r,u⟩ := tape_prices (questionPanel p s) m (fun i => (f i).val) a (half_pos e) (h _ _ mem s)
  have g : (tapeWidth m t:ℝ) ≤ D*((n:ℝ)+1)^(ε/2) := w _ _ r
  refine ⟨?_,?_,marked_tape f p small s⟩
  · rw [installTape,Nat.cast_mul]
    have l : 16*(tapeSetup t+2)+(m+1)*(n+1) ≤ tapeCells m t := by unfold tapeCells; omega
    apply (mul_le_mul ((Nat.cast_le.mpr l).trans r) g (by positivity) (by positivity)).trans
    rw [mul_mul_mul_comm,← Real.rpow_add (by positivity),show (2:ℝ)+ε/2+ε/2 = 2+ε by ring]
  rw [consultTape,Nat.cast_mul]
  apply (mul_le_mul u g (by positivity) (by positivity)).trans
  rw [mul_mul_mul_comm,← Real.rpow_add (by positivity),show (1:ℝ)+ε/2+ε/2 = 1+ε by ring]

end SparseFO
