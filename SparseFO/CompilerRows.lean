module
public import SparseFO.GraphPass

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {n l Q : ℕ} {P : Type} {E : Fin n → Fin n → Prop} {S : Finset (Fin n)}

/-- Directory and column positions visited by the compiler. In a
query the reply key selects just one of the inner alternatives. This
count reserves space for visiting the entire bank at every block. -/
def rowPositions (s : Simple E) : {l : ℕ} → {P : Type} → ScanRecipe Q l P →
    {S : Finset (Fin n)} → PrefixRun E (3*Radius Q) l S → ℕ
  | _,_,.read _,S,_ => S.card+1
  | _,_,@ScanRecipe.combine _ _ _ I _ _ src _,S,H =>
    (Fintype.card I + 2^Fintype.card I)*(S.card+1) + ∑ i, rowPositions s (src i) H
  | _,_,.any src,S,H => 2*(S.card+1)+rowPositions s src H
  | _,_,.around _ src,S,H => 3*(S.card+1)+rowPositions s src H
  | l,_,@ScanRecipe.split _ _ _ J _ _ src sub,S,H =>
    if S.Nonempty then
      let L := rankLayout E S (Radius Q)
      let p := rankPaths H L
      (∑ j, rowPositions s (src j) H) + 2*(S.card+1) +
        ∑ i, (joinRate J (dropSlots Q l) Q * ((ClusterPiece L i).card+1) +
          ∑ z, ∑ r, rowPositions s (sub z r) (AdvanceHistory s (p i) (piece_sub L i)))
    else 1

theorem rank_cluster {C T : Finset (Fin n)} {k : ℕ} (d : CutNames C T k) :
    (rankBlock E d).cluster = C := rfl

theorem row_positions (s : Simple E) (r : ScanRecipe Q l P)
    (H : PrefixRun E (3*Radius Q) l S) :
    rowPositions s r H = arrayWork (buildScan s r H) S.card := by
  induction r generalizing S with
  | read => rw [rowPositions,buildScan,arrayWork]
  | combine src tab ih =>
    simp only [rowPositions,buildScan,arrayWork,Fintype.card_fun,Fintype.card_bool,ih]
  | any _ ih | around _ _ ih => rw [rowPositions,buildScan,arrayWork,ih]
  | split src sub old child =>
    rw [rowPositions,buildScan]
    split
    · simp only [arrayWork,rank_cluster,rank_residual,old,child]
    next m =>
      have e := not_nonempty_iff_eq_empty.mp m
      simp [vacant,arrayWork,e]

theorem column_directory (s : Simple E) (r : ScanRecipe Q l P)
    (H : PrefixRun E (3*Radius Q) l S) (a : MarkInput n P) (x : Fin n)
    {u : Bool} (f : FitsRows (buildScan s r H) S u) :
    columnSteps x (buildScan s r H) S a ≤ 3*rowPositions s r H := by
  rw [row_positions]
  exact column_steps x f a

end
end SparseFO
