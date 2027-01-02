module
public import SparseFO.ColumnCorrect

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {n Q : ℕ} {P : Type}

/-- Counts array accesses with installed directories, Boolean tables and
distance rows. A scan has one spare slot. Charge directory entries,
column reads and writes, and the construction of reply vectors. Only
the branch actually selected by the stored replies is visited. -/
def columnSteps (x₀ : Fin n) : {P : Type} → MarkProgram n Q P → Finset (Fin n) →
    MarkInput n P → ℕ
  | _,.read _,S,_ => 3*(S.card+1)
  | _,@MarkProgram.combine _ _ _ I _ p _,S,a =>
    3*((Fintype.card I+1)*(S.card+1)) + ∑ i, columnSteps x₀ (p i) S a
  | _,.any A p,S,a => 2*(A.card+1)+(S.card+1)+columnSteps x₀ p A a
  | _,.around A _ p,S,a => 4*(A.card+1)+2*(S.card+1)+columnSteps x₀ p A a
  | _,@MarkProgram.split _ _ _ J _ _ _ k D _ _ p sub,S,a =>
    let src := storedArray fun j => columnRun x₀ (p j) S a
    (∑ j, columnSteps x₀ (p j) S a) + 5*(S.card+1) +
      ∑ i, (3*(joinRate J k Q*((D i).cluster.card+1)) +
        ∑ z, columnSteps x₀ (sub i z (replyBits (D i) src)) (D i).child (frozenBits (D i) src))

theorem selected_sum {I : Type} [Fintype I] {r : I} {a : ℕ} {b : I → ℕ} (v : a ≤ 3*b r) :
    a ≤ 3*∑ i, b i :=
  v.trans (Nat.mul_le_mul_left _ (single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ r)))

theorem column_steps (x₀ : Fin n) {p : MarkProgram n Q P} {S u}
    (h : FitsRows p S u) (a : MarkInput n P) :
    columnSteps x₀ p S a ≤ 3*arrayWork p S.card := by
  induction h with
  | read => rw [columnSteps,arrayWork]
  | @combine P I _ f S u tab good ih =>
    rw [columnSteps,arrayWork]
    conv => rhs; rw [mul_add,mul_sum]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.add_le_add_left (Fintype.card_pos (α := I → Bool)) _))) (sum_le_sum fun i _ => ih i a)
  | any _ _ ih | around _ _ ih =>
    rw [columnSteps,arrayWork]
    have := ih a
    omega
  | @split P I J _ _ k D route which src sub S base inside removed routed next prev children =>
    rw [columnSteps,arrayWork]
    conv => rhs; rw [mul_add,mul_add,mul_sum,mul_sum]
    apply Nat.add_le_add (Nat.add_le_add (sum_le_sum fun j _ => prev j a)
      (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)))
    apply sum_le_sum
    intro i _
    conv => rhs; rw [mul_add,mul_sum]
    apply Nat.add_le_add le_rfl
    apply sum_le_sum
    intro z _
    exact selected_sum (children i z _ _)

end
end SparseFO
