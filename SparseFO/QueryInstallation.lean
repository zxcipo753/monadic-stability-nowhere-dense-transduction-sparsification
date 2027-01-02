module
public import SparseFO.QueryArrays

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {K : ∀ X : Type, (X → X → Prop) → Prop} {P : Type} {n : ℕ}
    {E : Fin n → Fin n → Prop}

structure AnswerProgram (s : Simple E) (p : GraphQuestion P 0) where
  budget : ℕ
  loads : ℕ
  mass : ℕ → ℕ
  history : AccessTree s (Radius budget) (FreshRun E (3*Radius budget) univ) mass loads
  code : MarkProgram n budget P
  correct : ∀ a, finishQuestion p code a = true ↔ Sat (assignment E a) p Fin.elim0

theorem sentence_arrays (nd : NowhereDense K) (p : GraphQuestion P 0)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (E : Fin n → Fin n → Prop), K _ E → ∀ s : Simple E,
      ∃ g : AnswerProgram s p, (g.loads : ℝ) ≤ C*((n:ℝ)+1)^(2+ε) ∧
      ∀ a : MarkInput n P, (answerSteps g.code a : ℝ) ≤ C*((n:ℝ)+1)^(1+ε) := by
  obtain ⟨Q,C,c,t⟩ := question_tables nd p pos
  obtain ⟨A,d,z⟩ := preprocessing_access nd (Radius Q) pos
  refine ⟨max A (3*C+1),d.trans (le_max_left _ _),?_⟩
  intro n E mem s
  obtain ⟨W,g,tree,_,w,r,e⟩ := t n E mem s
  obtain ⟨v,j⟩ := access_tree tree
  refine ⟨⟨Q,v,W,j,g,e⟩,(z _ _ mem s W v j).trans (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (by positivity)),fun a => ?_⟩
  have lim : answerSteps g a ≤ 3*arrayWork g n+1 := by
    unfold answerSteps
    split
    next u => exact (r ⟨0,u⟩ a).trans (Nat.le_succ _)
    exact Nat.le_add_left _ _
  have h : (answerSteps g a : ℝ) ≤ 3*(arrayWork g n:ℝ)+1 := by exact_mod_cast lim
  apply h.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  rw [add_mul,one_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left w (by norm_num))
    (Real.one_le_rpow (by simp) (by positivity))

end
end SparseFO
