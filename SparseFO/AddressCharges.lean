module
public import SparseFO.AddressEvaluation

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {n k : ℕ} {P : Type} {E : Fin n → Fin n → Prop}

def directories (Q : ℕ) (s : Simple E) :=
  let H := FreshRun E (3*Radius Q) univ
  (n+1)*(rankVolume s (Radius Q) n H 0+1)

def prepareCharge (p : GraphQuestion P k) (fee : ℕ → ℕ) (s : Simple E) :=
  let r := emitQuestion p
  let H := FreshRun E (3*Radius r.1) univ
  let g := fromRecipes r.2 n E s
  compilerScale p fee (graphDepth r.1 s) *
    (rankMeter s H + directories r.1 s + buildVisits p g + (n+1)*arrayWork g n + n + 1)

def replyCharge (p : GraphQuestion P k) (fee : ℕ → ℕ) (s : Simple E) (a : MarkInput n P) :=
  let r := emitQuestion p
  compilerScale p fee (graphDepth r.1 s) * (answerSteps (fromRecipes r.2 n E s) a + n + 1)

theorem directory_count {K : ∀ X : Type, (X → X → Prop) → Prop} (nd : NowhereDense K)
    (Q : ℕ) {δ : ℝ} (pos : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → ∀ s : Simple E,
      (directories Q s:ℝ) ≤ C*((n:ℝ)+1)^(2+δ) := by
  obtain ⟨D,d,vol⟩ := recursive_sizes nd (Radius Q) pos
  refine ⟨D+1,by positivity,?_⟩
  intro n E mem s
  let H := FreshRun E (3*Radius Q) univ
  let W := rankVolume s (Radius Q) n H
  have a := (vol _ E mem s).2 W (rank_size (rank_volume s H n (by simp))) 0
  rw [Fintype.card_fin,Nat.cast_zero,zero_add] at a
  change (((n+1)*(W 0+1):ℕ):ℝ) ≤ _
  push_cast
  have u := add_le_add a (Real.one_le_rpow (show 1 ≤ (n:ℝ)+1 by simp)
    (show 0 ≤ 1+δ by positivity))
  apply (mul_le_mul_of_nonneg_left u (show 0 ≤ (n:ℝ)+1 by positivity)).trans
  rw [show (2:ℝ)+δ = 1+(1+δ) by ring,Real.rpow_add (by positivity) 1 (1+δ),Real.rpow_one]
  exact le_of_eq (by ring)

theorem physical_charges (p : GraphQuestion P k) (small : k ≤ 1)
    (fee : ℕ → ℕ) {K : ∀ X : Type, (X → X → Prop) → Prop} (nd : NowhereDense K)
    {δ : ℝ} (pos : 0 < δ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → ∀ s : Simple E,
      (prepareCharge p fee s:ℝ) ≤ A*((n:ℝ)+1)^(2+δ) ∧
      ∀ a, (replyCharge p fee s a:ℝ) ≤ B*((n:ℝ)+1)^(1+δ) := by
  let Q := (emitQuestion p).1
  let g := fromRecipes (emitQuestion p).2
  obtain ⟨c,t,h⟩ := synthesized_answers p small
  obtain ⟨D,d,work⟩ := rank_work t nd pos
  obtain ⟨B,b,w⟩ := rank_preprocessing nd (Radius Q) pos
  obtain ⟨M,m,dir⟩ := directory_count nd Q pos
  obtain ⟨R,sc⟩ := bounded_startup nd Q (compilerScale p fee)
  refine ⟨R*(B+M+(9*D+1)+D+1),R*((3*D+1)+1),by positivity,by positivity,?_⟩
  intro n E mem s
  let H := FreshRun E (3*Radius Q) univ
  have j := rank_meter (rank_volume s H n (by simp))
  have f := (h n E s).1
  have u := work n E mem s
  have len : (n:ℝ)+1 ≤ ((n:ℝ)+1)^(1+δ) := Real.self_le_rpow_of_one_le (by simp) (by linarith)
  have big : ((n:ℝ)+1)^(1+δ) ≤ ((n:ℝ)+1)^(2+δ) :=
    Real.rpow_le_rpow_of_exponent_le (by simp) (by linarith)
  have ext : ((n:ℝ)+1)*(arrayWork (g n E s) n:ℝ) ≤ D*((n:ℝ)+1)^(2+δ) := by
    apply (mul_le_mul_of_nonneg_left u (show 0 ≤ (n:ℝ)+1 by positivity)).trans
    rw [show (2:ℝ)+δ = 1+(1+δ) by ring,Real.rpow_add (by positivity) 1 (1+δ),Real.rpow_one]
    exact le_of_eq (by ring)
  have step := Nat.cast_le (α := ℝ) |>.mpr (sc _ _ mem s)
  constructor
  · unfold prepareCharge
    dsimp only
    push_cast
    rw [mul_assoc]
    apply mul_le_mul step _ (by positivity) (by positivity)
    conv => rhs; rw [add_mul,one_mul,add_mul,add_mul,add_mul]
    rw [add_assoc _ (n:ℝ) 1]
    exact add_le_add (add_le_add (add_le_add (add_le_add (w _ _ mem s _ _ j) (dir _ _ mem s))
      (build_space pos p f u)) ext) (len.trans big)
  intro a
  unfold replyCharge
  dsimp only
  push_cast
  rw [mul_assoc]
  apply mul_le_mul step _ (by positivity) (by positivity)
  rw [add_mul,one_mul,add_assoc _ (n:ℝ) 1]
  exact add_le_add (array_linear pos f u a) len

end
end SparseFO
