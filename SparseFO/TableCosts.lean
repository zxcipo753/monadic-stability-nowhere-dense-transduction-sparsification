module
public import SparseFO.TableRead

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {n Q k : ℕ} {P I J : Type}

theorem switch_writes [Fintype I] (route : Fin n → I) (which : Fin n → Option (Fin k)) :
    (writeSwitch route which).writes = n+n := by simp [writeSwitch,writeTable]

theorem truth_writes (n m i z : ℕ) (p : 0 < z) :
    1+(m+1)+n+z ≤ 8*(n+1)*((i+z)*(m+1)) := by
  have b : 1+(m+1)+n+z ≤ 8*(n+1)*(m+1)+8*(n+1)*(z-1)*(m+1) := by
    have e : z = z-1+1 := by omega
    have u := Nat.le_mul_of_pos_left (z-1) (show 0 < 8*(n+1) by omega)
    have v := Nat.le_mul_of_pos_right (8*(n+1)*(z-1)) (Nat.succ_pos m)
    nlinarith
  apply b.trans
  rw [← add_mul,← mul_one_add, mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

theorem block_writes (n t k m : ℕ) :
    1+k+t*(1+n)+(1+(k+1)) ≤ 8*(n+1)*((4+(t+1)*(k+2))*(m+1)) := by
  apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos m) |>.trans_eq (Nat.mul_assoc _ _ _))
  nlinarith [Nat.zero_le (n*t*k), Nat.zero_le (n*k), Nat.zero_le (t*k)]

theorem prepare_writes (x₀ : Fin n) {p : MarkProgram n Q P} {S u} (h : FitsRows p S u) :
    (prepareRows x₀ p S).writes ≤ 8*(n+1)*arrayWork p S.card := by
  induction h with
  | read => rw [prepareRows,arrayWork]; dsimp only; rw [slots_writes]; nlinarith
  | @combine P I _ p S u f v ih =>
    simp only [prepareRows,slots_writes,writeTable,writeFamily,arrayWork]
    conv => rhs; rw [mul_add,mul_sum]
    exact Nat.add_le_add (truth_writes _ _ _ _ Fintype.card_pos) (sum_le_sum fun i _ => ih i)
  | any _ _ ih =>
    simp only [prepareRows,slots_writes,arrayWork]
    conv => rhs; rw [mul_add]
    exact Nat.add_le_add (by nlinarith) ih
  | around _ _ ih =>
    simp only [prepareRows,slots_writes,ball_writes,arrayWork]
    conv => rhs; rw [mul_add]
    exact Nat.add_le_add (by nlinarith) ih
  | @split P I J _ _ k D route which src sub S base inside removed routed next prev children =>
    simp only [prepareRows,slots_writes,switch_writes,writeFamily,writeChoices,pins_writes,arrayWork]
    conv => rhs; rw [mul_add,mul_add,mul_sum,mul_sum]
    apply Nat.add_le_add (Nat.add_le_add (sum_le_sum fun j _ => prev j) (by nlinarith))
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [sum_add_distrib,← add_assoc 1,← add_assoc]
    conv => rhs; rw [mul_add,mul_sum]
    apply Nat.add_le_add
    · simp only [sum_const,card_univ,Fintype.card_option,Fintype.card_fin,smul_eq_mul,mul_one]
      exact block_writes _ _ _ _
    apply sum_le_sum; intro z _
    rw [mul_sum]
    exact sum_le_sum fun r _ => children i z r

end
end SparseFO
