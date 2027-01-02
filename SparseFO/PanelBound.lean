module
public import SparseFO.LowerColumns

@[expose] public section
open Finset Function
open scoped Classical
namespace SparseFO
noncomputable section
variable {n Q k : ℕ} {P I J D R : Type}

theorem lower_bound (x₀ : Fin n) {p : MarkProgram n Q P} {S u}
    (h : FitsRows p S u) (f : PinMap n P I) :
    panelMass (lowerRows x₀ p S f) ≤ 4 * arrayWork p S.card := by
  induction h generalizing I with
  | read =>
    rw [lowerRows,put_mass _ _ _ 2 (fun _ => rfl),arrayWork]
    omega
  | @combine _ J _ src S u tab good ih =>
    rw [lowerRows,combine_mass,arrayWork,mul_add]
    have h := Fintype.card_pos (α := J → Bool)
    have l : 1 ≤ Fintype.card (J → Bool)*(S.card+1) := Nat.mul_pos h (Nat.succ_pos _)
    have t : (∑ j, panelMass (lowerRows x₀ (src j) S f)) ≤ 4 * ∑ j, arrayWork (src j) S.card := by
      rw [mul_sum]
      exact sum_le_sum fun j _ => ih j _
    simp only [add_mul,mul_assoc,mul_add,mul_one] at l ⊢
    omega
  | any _ _ ih | around _ _ ih =>
    rw [lowerRows,lookup_mass,arrayWork]
    have := ih f
    omega
  | @split _ B J _ _ k d route which src sub S base inside removed routed next prev children =>
    rw [lowerRows,fork_mass,arrayWork,mul_add,mul_add]
    have m : (∑ j, panelMass (lowerRows x₀ (src j) S f)) ≤ 4 * ∑ j, arrayWork (src j) S.card := by
      rw [mul_sum]; exact sum_le_sum fun j _ => prev j f
    have c :
        (∑ i, ∑ z, ∑ r, panelMass (lowerRows x₀ (sub i z r) (d i).child
          (freezePins (d i) (bankPins J S)))) ≤
        4 * ∑ i, (joinRate J k Q * ((d i).cluster.card+1) +
          ∑ z, ∑ r, arrayWork (sub i z r) (d i).child.card) := by
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      rw [mul_add]
      apply le_add_left
      rw [mul_sum]
      apply sum_le_sum
      intro z _
      rw [mul_sum]
      exact sum_le_sum fun r _ => children i z r _
    omega

end
end SparseFO
