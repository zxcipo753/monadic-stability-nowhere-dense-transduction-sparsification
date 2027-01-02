module
public import SparseFO.UniformScans
public import SparseFO.QueryArrays

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {P : Type} {n Q k : ℕ}

def readAll (p : GraphQuestion P k) (g : MarkProgram n Q P) (a : MarkInput n P) :
    (Fin k → Fin n) → Bool :=
  if t : 0 < n then
    let v := columnRun ⟨0,t⟩ g univ a
    fun b => v (if r : 0 < k then b ⟨0,r⟩ else ⟨0,t⟩)
  else fun _ => emptyQuestion p

def graphAnswers (p : GraphQuestion P k) (g : Installed P Q) :=
  ∀ n (E : Fin n → Fin n → Prop) (s : Simple E), FitsRows (g n E s) univ true ∧
    ∀ a b, readAll p (g n E s) a b = true ↔ Sat (assignment E a) p b

theorem graph_answers (p : GraphQuestion P k) (small : k ≤ 1) :
    ∃ (Q : ℕ) (F : GTest P) (g : Installed P Q) (c : ℕ → ℕ),
      TracksInput F true g c ∧ graphAnswers p g := by
  obtain ⟨Q,F,b,t⟩ := graph_budget p (fun _ => 0) (AtSlot true 0) (fun _ => by simp [AtSlot])
  obtain ⟨g,c,h⟩ := uniform_scans b
  refine ⟨Q,F,g,c,h,?_⟩
  intro n E s
  obtain ⟨fit,e,_⟩ := h n E s
  refine ⟨fit,?_⟩
  intro a w
  rw [readAll]
  split
  next u =>
    let x : Fin n := if r : 0 < k then w ⟨0,r⟩ else ⟨0,u⟩
    have eq : (fun _ : ℕ => x) ∘ (fun _ : Fin k => 0) = w := by
      funext i
      have kp := Nat.zero_lt_of_lt i.isLt
      change x = w i
      rw [show x = w ⟨0,kp⟩ by simp [x,kp]]
      exact congrArg w (Fin.ext (by simp; omega))
    have y := t (layer s univ (fun j z => a j z = true)) (fun _ => mem_univ _) (fun _ => x)
    have y' := y.trans (iff_of_eq (congrArg (Sat (graphFacts (layer s univ (fun j z => a j z = true))) p) eq))
    rw [column_univ _ fit]
    exact (e a x (fun _ => mem_univ _)).trans y'
  next u =>
    obtain rfl : n = 0 := by omega
    exact empty_question _ _ _

/-- The same family works before the class and the slack are fixed.
The costs are the measured cover, distance and array operations. -/
theorem uniform_answers (p : GraphQuestion P k) (small : k ≤ 1) :
    ∃ (Q : ℕ) (g : Installed P Q), graphAnswers p g ∧
      ∀ K, NowhereDense K → ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → ∀ s : Simple E,
          let H := FreshRun E (3*Radius Q) univ
          let W := orderedVolume s (Radius Q) n H
          (∃ v, AccessTree s (Radius Q) H W v ∧ (v:ℝ) ≤ C*((n:ℝ)+1)^(2+ε)) ∧
          ∀ a, (answerSteps (g n E s) a:ℝ) ≤ C*((n:ℝ)+1)^(1+ε) := by
  obtain ⟨Q,F,g,c,t,h⟩ := graph_answers p small
  refine ⟨Q,g,h,?_⟩
  intro K nd ε pos
  obtain ⟨D,d,r⟩ := uniform_work t nd pos
  obtain ⟨B,b,w⟩ := preprocessing_access nd (Radius Q) pos
  refine ⟨max B (3*D+1),b.trans (le_max_left _ _),?_⟩
  intro n E mem s H W
  obtain ⟨v,j⟩ := access_tree (ordered_volume s H n (by simp))
  exact ⟨⟨v,j,(w _ _ mem s W v j).trans (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (by positivity))⟩,fun a =>
      (array_linear pos (h n E s).1 (r n E mem s) a).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

end
end SparseFO
