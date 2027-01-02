module
public import SparseFO.CompilationVisits

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {P : Type} {n k : ℕ} {E : Fin n → Fin n → Prop}

def buildTime (p : GraphQuestion P k) (s : Simple E) :=
  allocationSteps p (fun _ => 0) s * cellWidth p (fun _ => 0) s

def assignmentTime (p : GraphQuestion P k) (s : Simple E) (a : MarkInput n P) :=
  markingSteps p (fun _ => 0) s a * cellWidth p (fun _ => 0) s

theorem timed_evaluator (p : GraphQuestion P k) (small : k ≤ 1) (fee : ℕ → ℕ)
    {K : ∀ X : Type, (X → X → Prop) → Prop} (nd : NowhereDense K)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → ∀ s : Simple E,
      ((allocationSteps p fee s * cellWidth p fee s:ℕ):ℝ) ≤ C*((n:ℝ)+1)^(2+ε) ∧
      ∀ a, ((markingSteps p fee s a * cellWidth p fee s:ℕ):ℝ) ≤ C*((n:ℝ)+1)^(1+ε) := by
  obtain ⟨C,c,t⟩ := address_time p small fee nd pos
  refine ⟨C,c,?_⟩
  intro n E mem s
  obtain ⟨b,h⟩ := t _ _ mem s
  exact ⟨le_trans (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (allocation_steps p fee s))) b,
    fun a => le_trans (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (marking_steps p fee s a))) (h a)⟩

theorem compiled_evaluator (p : GraphQuestion P k) (small : k ≤ 1) :
    (∀ n (E : Fin n → Fin n → Prop) (s : Simple E) a b,
      addressRun p s a b = true ↔ Sat (assignment E a) p b) ∧
    ∀ K, NowhereDense K → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → ∀ s : Simple E,
        (buildTime p s:ℝ) ≤ C*((n:ℝ)+1)^(2+ε) ∧
        ∀ a, (assignmentTime p s a:ℝ) ≤ C*((n:ℝ)+1)^(1+ε) :=
  ⟨fun _ _ s => address_correct p small s,
    fun _ nd _ pos => timed_evaluator p small (fun _ => 0) nd pos⟩

def matrixEvaluator (p : GraphQuestion P k) (bits : Fin n → Fin n → Bool)
    (s : Simple (matrixGraph bits)) := addressRun p s

theorem compiled_matrix (p : GraphQuestion P k) (small : k ≤ 1) (bits : Fin n → Fin n → Bool)
    (s : Simple (matrixGraph bits)) :
    (∀ S, matrixLists bits S = rankLists (matrixGraph bits) S) ∧
    ∀ a b, matrixEvaluator p bits s a b = true ↔ Sat (assignment (matrixGraph bits) a) p b :=
  ⟨matrix_lists bits,address_correct p small s⟩

end
end SparseFO
