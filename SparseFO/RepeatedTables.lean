module
public import SparseFO.CachedCompiler

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {n l Q : ℕ} {P : Type} {E : Fin n → Fin n → Prop} {S : Finset (Fin n)}

/-- At a split reserve the cost of the whole partition pass, including
intact blocks. At a radius test reserve that pass again. Distinct
branches may repeat this work. -/
def tableRepeats (s : Simple E) (b : ℕ) : {l : ℕ} → {P : Type} → ScanRecipe Q l P →
    {S : Finset (Fin n)} → PrefixRun E (3*Radius Q) l S → ℕ
  | _,_,.read _,_,_ => 0
  | _,_,@ScanRecipe.combine _ _ _ _ _ _ src _,_,H =>
    ∑ i, tableRepeats s b (src i) H
  | _,_,.any src,_,H => tableRepeats s b src H
  | _,_,.around _ src,_,H => graphPass s Q b H + tableRepeats s b src H
  | _,_,@ScanRecipe.split _ _ _ _ _ _ src sub,S,H =>
    if S.Nonempty then
      let L := rankLayout E S (Radius Q)
      let p := rankPaths H L
      graphPass s Q b H + (∑ j, tableRepeats s b (src j) H) +
        ∑ i, ∑ z, ∑ t, tableRepeats s b (sub z t)
          (AdvanceHistory s (p i) (piece_sub L i))
    else 0

theorem child_pass_sum (s : Simple E) (b : ℕ) (H : PrefixRun E (3*Radius Q) l S)
    (m : S.Nonempty) :
    let L := rankLayout E S (Radius Q)
    (∑ i, graphPass s Q b (AdvanceHistory s (rankPaths H L i) (piece_sub L i))) ≤
      graphPass s Q b H := by
  intro L
  conv => rhs; rw [graphPass,ite_eq_left m]
  exact (sum_le_sum fun i _ => Nat.le_add_left _ _).trans (Nat.le_add_left _ _)

theorem table_repeats (s : Simple E) (b : ℕ) (r : ScanRecipe Q l P)
    (H : PrefixRun E (3*Radius Q) l S) :
    tableRepeats s b r H ≤ recipeSize r * graphPass s Q b H := by
  induction r generalizing S with
  | read => exact Nat.zero_le _
  | combine src tab ih =>
    rw [tableRepeats,recipeSize,add_mul,sum_mul]
    exact (sum_le_sum fun i _ => ih i H).trans (Nat.le_add_left _ _)
  | any src ih =>
    rw [tableRepeats,recipeSize,add_mul]
    exact (ih H).trans (Nat.le_add_left _ _)
  | around d src ih =>
    rw [tableRepeats,recipeSize,add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (by omega)) (ih H)
  | split src sub old child =>
    rw [tableRepeats]
    split
    next m =>
      rw [recipeSize]
      dsimp only
      rw [add_mul,add_mul, sum_mul (f := fun j => recipeSize (src j))]
      apply Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_left _ (by omega))
        (sum_le_sum fun i _ => old i H))
      apply le_trans _ (Nat.mul_le_mul_left _ (child_pass_sum s b H m))
      rw [mul_sum]
      apply sum_le_sum; intro i _
      rw [sum_mul]
      apply sum_le_sum; intro z _
      rw [sum_mul]
      exact sum_le_sum fun t _ => child z t _
    exact Nat.zero_le _

end
end SparseFO
