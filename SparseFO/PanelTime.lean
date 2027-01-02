module
public import SparseFO.AnswerArray
public import SparseFO.AddressTime

@[expose] public section
open Finset Function
open scoped Classical
namespace SparseFO
noncomputable section
variable {n Q k : ℕ} {P I J D R : Type}

variable {E : Fin n → Fin n → Prop}

def questionPanel (p : GraphQuestion P k) (s : Simple E) : Assembly n P :=
  writeAnswers p (fromRecipes (emitQuestion p).2 n E s)

def panelAnswers (t : Loaded n P) (a : MarkInput n P) : (Fin k → Fin n) → Bool :=
  let data := panelRun t (externalRows a)
  answerAt data

theorem panel_answers (p : GraphQuestion P k) (small : k ≤ 1) (s : Simple E)
    (a : MarkInput n P) (b : Fin k → Fin n) :
    panelAnswers (loadPanel (questionPanel p s)) a b = true ↔ Sat (assignment E a) p b := by
  obtain ⟨_,_,t⟩ := synthesized_answers p small
  exact (congrArg (· = true) (written_answers p (fromRecipes (emitQuestion p).2 n E s) a b)
    |> iff_of_eq).trans ((t n E s).2 a b)

def panelSize (p : Assembly n P) := loadVisits p + runVisits (loadPanel p) + 1

def panelWidth (p : Assembly n P) := BinaryLength (5*panelSize p+n+1)

/-- Word instruction charges with a common allowance for decoding,
reading operands, allocating or advancing a slot, and writing back.
Include a final output read and a terminating instruction. -/
def installTime (p : Assembly n P) := 32*(loadVisits p+2)*panelWidth p
def accessTime (p : Assembly n P) := 32*(runVisits (loadPanel p)+2)*panelWidth p

theorem panel_budget (p : Assembly n P) :
    32*(runVisits (loadPanel p)+2) ≤ 320*panelMass p ∧
    panelSize p ≤ 32*(loadVisits p+2) + 32*(runVisits (loadPanel p)+2) ∧
    32*(loadVisits p+2) + 32*(runVisits (loadPanel p)+2) ≤ (n+1)*(768*panelMass p) := by
  have r := run_panel_visits p
  have h := installed_volume p
  have one := panel_pos p
  have b := Nat.le_mul_of_pos_left (panelMass p) (by omega : 0 < n+1)
  rw [mul_assoc 20] at h
  unfold panelSize
  rw [mul_left_comm (n+1) 768]
  omega

variable {K : ∀ X : Type, (X → X → Prop) → Prop}

theorem question_mass (p : GraphQuestion P k) (small : k ≤ 1)
    (nd : NowhereDense K) {δ : ℝ} (d : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → ∀ s : Simple E,
      (panelMass (questionPanel p s):ℝ) ≤ C*((n:ℝ)+1)^(1+δ) := by
  obtain ⟨_,t,u⟩ := synthesized_answers p small
  obtain ⟨A,a,b⟩ := rank_work t nd d
  refine ⟨4*(A+1),by positivity,?_⟩
  intro n E mem s
  apply (Nat.cast_le (α := ℝ) |>.mpr (output_mass p (u n E s).1)).trans
  push_cast
  rw [mul_assoc,add_mul,one_mul,add_assoc _ (n:ℝ) 1]
  exact mul_le_mul_of_nonneg_left (add_le_add (b n E mem s)
    (Real.self_le_rpow_of_one_le (by simp) (by linarith))) (by positivity)

theorem panel_prices (p : Assembly n P) {C δ : ℝ} (_b : 0 ≤ C)
    (u : (panelMass p:ℝ) ≤ C*((n:ℝ)+1)^(1+δ)) :
    (panelSize p:ℝ) ≤ 768*C*((n:ℝ)+1)^(2+δ) ∧
    ((32*(loadVisits p+2):ℕ):ℝ) ≤ 768*C*((n:ℝ)+1)^(2+δ) ∧
    ((32*(runVisits (loadPanel p)+2):ℕ):ℝ) ≤ 768*C*((n:ℝ)+1)^(1+δ) := by
  obtain ⟨r,e,h⟩ := panel_budget p
  have m : ((32*(loadVisits p+2) + 32*(runVisits (loadPanel p)+2):ℕ):ℝ) ≤
      768*C*((n:ℝ)+1)^(2+δ) := by
    apply (Nat.cast_le.mpr h).trans
    push_cast
    rw [show (2:ℝ)+δ = 1+(1+δ) by ring,Real.rpow_add (by positivity) 1,Real.rpow_one]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u (by positivity))
      (by positivity)).trans (le_of_eq (by ring))
  refine ⟨(Nat.cast_le.mpr e).trans m,(Nat.cast_le.mpr (Nat.le_add_right _ _)).trans m,?_⟩
  apply (Nat.cast_le.mpr r).trans
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  exact mul_le_mul (by norm_num) u (by positivity) (by positivity)

theorem panel_evaluation (p : GraphQuestion P k) (small : k ≤ 1) (nd : NowhereDense K)
    {ε : ℝ} (e : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → ∀ s : Simple E,
      let code := questionPanel p s
      (installTime code:ℝ) ≤ C*((n:ℝ)+1)^(2+ε) ∧
      (accessTime code:ℝ) ≤ C*((n:ℝ)+1)^(1+ε) ∧
      ∀ a b, panelAnswers (loadPanel code) a b = true ↔ Sat (assignment E a) p b := by
  obtain ⟨A,a,m⟩ := question_mass p small nd (half_pos e)
  obtain ⟨B,b,w⟩ := directory_width_bound (half_pos e) (show (0:ℝ) ≤ 768*A by positivity)
  refine ⟨768*A*B,by positivity,?_⟩
  intro n E mem s code
  obtain ⟨r,t,u⟩ := panel_prices code a (m n E mem s)
  have d : (panelWidth code:ℝ) ≤ B*((n:ℝ)+1)^(ε/2) := w _ _ r
  refine ⟨?_,?_,panel_answers p small s⟩
  · rw [installTime,Nat.cast_mul]
    apply (mul_le_mul t d (by positivity) (by positivity)).trans
    rw [mul_mul_mul_comm,← Real.rpow_add (by positivity),show (2:ℝ)+ε/2+ε/2 = 2+ε by ring]
  rw [accessTime,Nat.cast_mul]
  apply (mul_le_mul u d (by positivity) (by positivity)).trans
  rw [mul_mul_mul_comm,← Real.rpow_add (by positivity),show (1:ℝ)+ε/2+ε/2 = 1+ε by ring]

end
end SparseFO
