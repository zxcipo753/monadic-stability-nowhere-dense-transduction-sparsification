module
public import SparseFO.AddressCharges

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {n k : ℕ} {P : Type} {E : Fin n → Fin n → Prop}

/-- Width sufficient for distinct addresses even with a new cell
for each charged visit, plus the input and the reserved position. -/
def cellWidth (p : GraphQuestion P k) (fee : ℕ → ℕ) (s : Simple E) :=
  BinaryLength (5 * prepareCharge p fee s + n + 1)

theorem workspace_limit (p : GraphQuestion P k) (fee : ℕ → ℕ) (small : k ≤ 1)
    (s : Simple E) (a : MarkInput n P) :
    replyCharge p fee s a ≤ 4 * prepareCharge p fee s := by
  obtain ⟨_,_,t⟩ := synthesized_answers p small
  have v := array_steps (t n E s).1 a
  unfold replyCharge prepareCharge
  dsimp only
  rw [mul_left_comm 4]
  apply Nat.mul_le_mul_left
  have t' := Nat.le_mul_of_pos_left (arrayWork (fromRecipes (emitQuestion p).2 n E s) n) (by omega : 0 < n+1)
  omega

theorem directory_width_bound {C δ : ℝ} (p : 0 < δ) (c : 0 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n v : ℕ, (v:ℝ) ≤ C*((n:ℝ)+1)^(2+δ) →
      (BinaryLength (5*v+n+1):ℝ) ≤ D*((n:ℝ)+1)^δ := by
  let u := δ/(2+δ)
  have pos : 0 < u := by unfold u; positivity
  let A := 1/(u*Real.log 2)+1
  have a : 0 ≤ A := by
    have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
    unfold A; positivity
  refine ⟨A*(5*C+2)^u,by positivity,?_⟩
  intro n v h
  let x := (n:ℝ)+1
  have one : 1 ≤ x := by simp [x]
  have z : 0 < x := by linarith
  have l : x ≤ x^(2+δ) := Real.self_le_rpow_of_one_le one (by linarith)
  have e : (↑(5*v+n+1:ℕ):ℝ)+1 ≤ (5*C+2)*x^(2+δ) := by
    push_cast
    change (v:ℝ) ≤ C*x^(2+δ) at h
    rw [add_mul,mul_assoc]
    linarith [show x = (n:ℝ)+1 from rfl]
  apply (length_bound pos (5*v+n+1)).trans
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) e pos.le) a).trans
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul z.le,
      show (2+δ)*u = δ by unfold u; field_simp,← mul_assoc]

theorem address_time (p : GraphQuestion P k) (small : k ≤ 1) (fee : ℕ → ℕ)
    {K : ∀ X : Type, (X → X → Prop) → Prop} (nd : NowhereDense K)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → ∀ s : Simple E,
      ((prepareCharge p fee s * cellWidth p fee s:ℕ):ℝ) ≤ C*((n:ℝ)+1)^(2+ε) ∧
      ∀ a, ((replyCharge p fee s a * cellWidth p fee s:ℕ):ℝ) ≤ C*((n:ℝ)+1)^(1+ε) := by
  obtain ⟨A,B,a,b,price⟩ := physical_charges p small fee nd (half_pos pos)
  obtain ⟨D,d,len⟩ := directory_width_bound (half_pos pos) a
  refine ⟨max (A*D) (B*D),by positivity,?_⟩
  intro n E mem s
  obtain ⟨u,v⟩ := price n E mem s
  have w : (cellWidth p fee s:ℝ) ≤ D*((n:ℝ)+1)^(ε/2) := len _ _ u
  constructor
  · rw [Nat.cast_mul]
    apply (mul_le_mul u w (by positivity) (by positivity)).trans
    rw [mul_mul_mul_comm,← Real.rpow_add (by positivity),show (2:ℝ)+ε/2+ε/2 = 2+ε by ring]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  intro z
  rw [Nat.cast_mul]
  apply (mul_le_mul (v z) w (by positivity) (by positivity)).trans
  rw [mul_mul_mul_comm,← Real.rpow_add (by positivity),show (1:ℝ)+ε/2+ε/2 = 1+ε by ring]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end
end SparseFO
