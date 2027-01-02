module
public import SparseFO.ArrayScan

@[expose] public section
open Function Finset
namespace SparseFO
open scoped Classical
noncomputable section
variable {n k m l Q : ℕ} {P I J : Type} {E : Fin n → Fin n → Prop} {g : BitStore}
    {S C T : Finset (Fin n)}

def lookupTicks (g : BitStore) (S : Finset (Fin n)) (b : ℕ) :=
  if S.Nonempty then (siteCode b).steps n g (maskWord S)+1 else 0

theorem lookup_ticks (e : ShowsGraph g E) (s : Simple E) (b : ℕ)
    (H : PrefixRun E (3*Radius Q) l S) :
    lookupTicks g S b ≤ 16*graphPass s Q b H := by
  rw [lookupTicks,graphPass]
  split
  next a => exact (site_price e a Q b).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  exact Nat.zero_le _

theorem cluster_ticks (e : ShowsGraph g E) (s : Simple E) (b : ℕ)
    (H : PrefixRun E (3*Radius Q) l S) (a : S.Nonempty) :
    let L := rankLayout E S (Radius Q)
    (∑ i, lookupTicks g (ClusterPiece L i) b) ≤ 16*graphPass s Q b H := by
  intro L
  rw [graphPass,ite_eq_left a]
  dsimp only
  rw [mul_add,mul_sum]
  apply le_add_left
  apply sum_le_sum
  intro i _
  obtain ⟨x,t,_⟩ := piece_center L i
  have z : (ClusterPiece L i).Nonempty := ⟨x,t⟩
  rw [lookupTicks,ite_eq_left z]
  exact (site_price e z Q b).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

/-- Count every path-table construction made during compilation.
The fork builds a vector of cluster tables once before dispatching
replies. Unselected and duplicated subtrees are still visited. -/
def scanSites (g : BitStore) (s : Simple E) (b : ℕ) : {l : ℕ} → {P : Type} → ScanRecipe Q l P →
    {S : Finset (Fin n)} → PrefixRun E (3*Radius Q) l S → ℕ
  | _,_,.read _,_,_ => 0
  | _,_,@ScanRecipe.combine _ _ _ _ _ _ src _,_,H =>
    ∑ i, scanSites g s b (src i) H
  | _,_,.any src,_,H => scanSites g s b src H
  | _,_,.around _ src,S,H => lookupTicks g S b + scanSites g s b src H
  | _,_,@ScanRecipe.split _ _ _ _ _ _ src sub,S,H =>
    if S.Nonempty then
      let L := rankLayout E S (Radius Q)
      let p := rankPaths H L
      (∑ i, lookupTicks g (ClusterPiece L i) b) + (∑ j, scanSites g s b (src j) H) +
        ∑ i, ∑ z, ∑ t, scanSites g s b (sub z t)
          (AdvanceHistory s (p i) (piece_sub L i))
    else 0

theorem scan_sites (e : ShowsGraph g E) (s : Simple E) (b : ℕ) (r : ScanRecipe Q l P)
    (H : PrefixRun E (3*Radius Q) l S) :
    scanSites g s b r H ≤ 16*tableRepeats s b r H := by
  induction r generalizing S with
  | read => exact Nat.zero_le _
  | combine src tab ih =>
    rw [scanSites,tableRepeats,mul_sum]
    exact sum_le_sum fun i _ => ih i _
  | any src ih =>
    rw [scanSites,tableRepeats]
    exact ih H
  | around d src ih =>
    rw [scanSites,tableRepeats,mul_add]
    exact Nat.add_le_add (lookup_ticks e s b H) (ih H)
  | split src sub old child =>
    rw [scanSites,tableRepeats]
    split
    next a =>
      dsimp only
      rw [mul_add,mul_add,mul_sum,mul_sum]
      apply Nat.add_le_add (Nat.add_le_add (cluster_ticks e s b H a)
        (sum_le_sum fun i _ => old i H))
      apply sum_le_sum; intro i _
      rw [mul_sum]
      apply sum_le_sum; intro z _
      rw [mul_sum]
      exact sum_le_sum fun t _ => child z t _
    exact Nat.zero_le _

end
end SparseFO
