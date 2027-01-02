module
public import SparseFO.QueryInstallation

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {I P : Type} [Fintype I] {n : ℕ} {E : Fin n → Fin n → Prop}
    {K : ∀ X : Type, (X → X → Prop) → Prop}
    (p : I → GraphQuestion P 0) {s : Simple E} (b : ∀ i, AnswerProgram s (p i))

def replyTo (t : I × MarkInput n P) :=
  finishQuestion (p t.1) (b t.1).code t.2

def batchLoads := ∑ i, (b i).loads

def batchScans (l : List (I × MarkInput n P)) :=
  (l.map fun t => answerSteps (b t.1).code t.2).sum

omit [Fintype I] in
theorem batch_answers (l : List (I × MarkInput n P)) :
    ∀ t ∈ l, replyTo p b t = true ↔ Sat (assignment E t.2) (p t.1) Fin.elim0 :=
  fun t _ => (b t.1).correct t.2

omit [Fintype I] in
theorem batch_scans {C : ℝ} (h : ∀ i a, (answerSteps (b i).code a:ℝ) ≤ C)
    (l : List (I × MarkInput n P)) : (batchScans p b l:ℝ) ≤ l.length*C := by
  induction l with
  | nil => simp [batchScans]
  | cons t l ih =>
    rw [batchScans,List.map_cons,List.sum_cons,Nat.cast_add,List.length_cons,
      Nat.cast_add_one,add_comm,add_mul,one_mul]
    exact add_le_add ih (h t.1 t.2)

/-- One installation per formula. Quantification over transcripts comes
after installation, so a later marking may depend on earlier replies. -/
theorem query_batches (nd : NowhereDense K) {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (E : Fin n → Fin n → Prop), K _ E → ∀ s : Simple E,
      ∃ b : ∀ i, AnswerProgram s (p i),
        (batchLoads p b : ℝ) ≤ C*((n:ℝ)+1)^(2+ε) ∧
        ∀ l : List (I × MarkInput n P),
          (batchScans p b l : ℝ) ≤ l.length * (C*((n:ℝ)+1)^(1+ε)) ∧
          ∀ t ∈ l, replyTo p b t = true ↔ Sat (assignment E t.2) (p t.1) Fin.elim0 := by
  choose c z a using fun i => sentence_arrays nd (p i) pos
  refine ⟨∑ i, c i,sum_nonneg (fun i _ => z i),?_⟩
  intro n E mem s
  choose bank load scan using fun i => a i n E mem s
  refine ⟨bank,?_,fun l => ⟨batch_scans _ _ ?_ l,batch_answers p bank l⟩⟩
  · rw [batchLoads,Nat.cast_sum,sum_mul]
    exact sum_le_sum fun i _ => load i
  intro i v
  exact (scan i v).trans (mul_le_mul_of_nonneg_right
    (single_le_sum (f := c) (fun j _ => z j) (mem_univ _)) (by positivity))

end
end SparseFO
