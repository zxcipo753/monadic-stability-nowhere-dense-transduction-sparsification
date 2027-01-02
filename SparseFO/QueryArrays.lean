module
public import SparseFO.TreeAccess
public import SparseFO.HostAnswers

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {K : ∀ X : Type, (X → X → Prop) → Prop} {P : Type} {n Q : ℕ}

def unaryArray (g : MarkProgram n Q P) (a : MarkInput n P) : Fin n → Bool :=
  if h : 0 < n then columnRun ⟨0,h⟩ g univ a else fun _ => false

def answerSteps (g : MarkProgram n Q P) (a : MarkInput n P) :=
  if h : 0 < n then columnSteps ⟨0,h⟩ g univ a else 1

theorem array_steps {u : Bool} {g : MarkProgram n Q P} (h : FitsRows g univ u)
    (a : MarkInput n P) : answerSteps g a ≤ 3*arrayWork g n + 1 := by
  rw [answerSteps]
  split
  next t => exact (show columnSteps ⟨0,t⟩ g univ a ≤ 3*arrayWork g n by
    simpa using column_steps ⟨0,t⟩ h a).trans (Nat.le_succ _)
  exact Nat.le_add_left _ _

theorem array_linear {ε C : ℝ} (v : 0 < ε) {g : MarkProgram n Q P} {u}
    (h : FitsRows g univ u) (b : (arrayWork g n : ℝ) ≤ C*((n:ℝ)+1)^(1+ε))
    (a : MarkInput n P) :
    (answerSteps g a : ℝ) ≤ (3*C+1)*((n:ℝ)+1)^(1+ε) := by
  have t : (answerSteps g a : ℝ) ≤ 3*(arrayWork g n:ℝ)+1 := by
    exact_mod_cast array_steps h a
  rw [add_mul,one_mul,mul_assoc]
  exact t.trans (add_le_add (mul_le_mul_of_nonneg_left b (by norm_num))
    (Real.one_le_rpow (by simp) (by positivity)))

theorem unary_arrays (nd : NowhereDense K) (p : GraphQuestion P 1)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ (Q : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (n : ℕ) (E : Fin n → Fin n → Prop), K _ E → ∀ s : Simple E,
      ∃ (W : ℕ → ℕ) (v : ℕ) (g : MarkProgram n Q P),
        AccessTree s (Radius Q) (FreshRun E (3*Radius Q) univ) W v ∧
        (v:ℝ) ≤ C*((n:ℝ)+1)^(2+ε) ∧
        ∀ a : MarkInput n P, (answerSteps g a : ℝ) ≤ C*((n:ℝ)+1)^(1+ε) ∧
        ∀ x, unaryArray g a x = true ↔ Sat (assignment E a) p (fun _ => x) := by
  obtain ⟨Q,F,b,t⟩ := graph_budget p (fun _ => 0) (AtSlot true 0) (fun _ => by simp [AtSlot])
  obtain ⟨C,c,v⟩ := marked_time nd b pos
  obtain ⟨A,d,z⟩ := preprocessing_access nd (Radius Q) pos
  refine ⟨Q,max A (3*C+1),d.trans (le_max_left _ _),?_⟩
  intro n E mem s
  obtain ⟨W,g,tree,fit,e,_,w⟩ := v n E mem s
  obtain ⟨r,j⟩ := access_tree tree
  refine ⟨W,r,g,j,(z _ _ mem s W r j).trans (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (by positivity)),fun a => ⟨(array_linear pos fit w a).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),?_⟩⟩
  intro x
  rw [unaryArray,dite_eq_left (Nat.zero_lt_of_lt x.isLt),column_univ _ fit]
  exact (e a x (fun _ => mem_univ _)).trans
    (t (layer s univ (fun j y => a j y = true)) (fun _ => mem_univ _) (fun _ => x))

end
end SparseFO
