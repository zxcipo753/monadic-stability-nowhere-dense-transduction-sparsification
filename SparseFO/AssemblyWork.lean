module
public import SparseFO.RecipeDepth
public import SparseFO.TableQuestions

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {n Q k : ℕ} {P : Type}

/-- Visits while expanding a finite recipe against an indexed cover.
The split scans all global positions for every block, even when the
block is tiny. Every alternative is built. The distance tables of
the live and intact sets are shared, as in AccessTree. -/
def assemblyVisits : {P : Type} → MarkProgram n Q P → ℕ → ℕ
  | _,.read _,m => 1+m
  | _,@MarkProgram.combine _ _ _ I _ src _,m =>
    Fintype.card I + Fintype.card (I → Bool) + ∑ i, assemblyVisits (src i) m
  | _,.any _ p,m => (m+1) + assemblyVisits p m
  | _,.around _ _ p,m => (n+1)*(m+1) + assemblyVisits p m
  | _,@MarkProgram.split _ _ _ J _ _ _ k D _ _ src sub,m =>
    (∑ j, assemblyVisits (src j) m) + 2*(n+1) +
    ∑ i, ((n+1)*(4 + (k+2) + Fintype.card (Frozen J k Q)) +
      ∑ z, ∑ r, assemblyVisits (sub i z r) (D i).child.card)

theorem assembly_visits (p : MarkProgram n Q P) (m : ℕ) :
    assemblyVisits p m ≤ (n+1)*arrayWork p m := by
  induction p generalizing m with
  | read =>
    rw [assemblyVisits,arrayWork,add_comm 1]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  | @combine P I _ src tab ih =>
    rw [assemblyVisits,arrayWork,mul_add,mul_sum]
    exact Nat.add_le_add ((Nat.le_mul_of_pos_right _ (Nat.succ_pos m)).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))) (sum_le_sum fun i _ => ih i m)
  | any _ _ ih | around _ _ _ ih =>
    rw [assemblyVisits,arrayWork]
    conv => rhs; rw [mul_add]
    apply Nat.add_le_add _ (ih m)
    nlinarith
  | @split P J I _ _ k D route which src sub before after =>
    rw [assemblyVisits,arrayWork]
    conv => rhs; rw [mul_add,mul_add,mul_sum,mul_sum]
    apply Nat.add_le_add (Nat.add_le_add (sum_le_sum fun i _ => before i m) (by nlinarith))
    apply sum_le_sum
    intro i _
    conv => rhs; rw [mul_add,mul_sum]
    apply Nat.add_le_add
    · apply Nat.mul_le_mul_left
      refine le_trans ?_ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      rw [joinRate]
      nlinarith
    apply sum_le_sum; intro z _
    rw [mul_sum]
    exact sum_le_sum fun r _ => after i z r _

def buildVisits (p : GraphQuestion P k) (g : MarkProgram n Q P) :=
  (writeQuestion p g).writes + assemblyVisits g n

theorem build_visits (p : GraphQuestion P k) {g : MarkProgram n Q P} {u}
    (h : FitsRows g univ u) :
    buildVisits p g ≤ 9*(n+1)*arrayWork g n + 1 := by
  apply (Nat.add_le_add (question_writes p h) (assembly_visits g n)).trans
  exact le_of_eq (by ring)

theorem build_space {δ C : ℝ} (d : 0 < δ) (p : GraphQuestion P k)
    {g : MarkProgram n Q P} {u} (h : FitsRows g univ u)
    (b : (arrayWork g n : ℝ) ≤ C*((n:ℝ)+1)^(1+δ)) :
    (buildVisits p g:ℝ) ≤ (9*C+1)*((n:ℝ)+1)^(2+δ) := by
  apply (Nat.cast_le (α := ℝ)).mpr (build_visits p h) |>.trans
  push_cast
  rw [add_mul,one_mul]
  refine add_le_add ((mul_le_mul_of_nonneg_left b (by positivity)).trans ?_)
    (Real.one_le_rpow (by simp) (by positivity))
  rw [show (2:ℝ)+δ = 1+(1+δ) by ring,Real.rpow_add (by positivity) 1 (1+δ),Real.rpow_one]
  exact le_of_eq (by ring)

end
end SparseFO
