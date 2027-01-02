module
public import SparseFO.WalkBudget
public import SparseFO.NumericScan

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {n l Q b : ℕ} {P : Type} {S : Finset (Fin n)} {g : BitStore}
    {E : Fin n → Fin n → Prop}

/-- Shared data of a single dispatch. The two lists of charges follow the
physical block lists. Path tables on intact clusters are charged separately. -/
def forkVisits (n : ℕ) (g d : BitStore) (l r : ℕ) :=
  let B := traceBlocks n g d r
  (siteCode (3*r)).steps n g d + 1 + (listOrderVisits n g d r +
    (B.map (memberScans n)).sum) + (B.map fun _ => historyScans n l r).sum

theorem fork_visits (e : ShowsGraph g E) (s : Simple E) (H : PrefixRun E (3*Radius Q) l S)
    (m : S.Nonempty) (cap : (l+rankDepth s H+1)*(3*Radius Q+2) ≤ b) :
    forkVisits n g (maskWord S) l (Radius Q) ≤ 24*graphPass s Q b H := by
  classical
  have rb : 3*Radius Q ≤ b := by
    have : 3*Radius Q+2 ≤ (l+rankDepth s H+1)*(3*Radius Q+2) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have lb := (Nat.mul_le_mul_right _ (show l ≤ l+rankDepth s H+1 by omega)).trans cap
  have node := order_visits e m Q b
  have start := (Nat.succ_le_succ (site_monotone e S rb)).trans (site_price e m Q b)
  rw [forkVisits,graphPass,ite_eq_left m]
  dsimp only
  rw [mul_add,mul_sum]
  apply Nat.add_le_add (by omega)
  rw [trace_blocks e,plain_blocks,List.map_map,mapped_tally]
  apply sum_le_sum
  intro i _
  simp only [comp_apply]
  have j := history_scans (E := E) (S := ClusterPiece (rankLayout E S (Radius Q)) i)
    ⟨_,(head_vertex _ i).1⟩ lb
  omega

/-- This counts the layouts and histories rebuilt when the recipe is
traversed. It follows every physical alternative, including both sides
of every reply test. The same live set can occur more than once. -/
def dispatchVisits (n : ℕ) (g : BitStore) (x₀ : Fin n) :
    {l : ℕ} → {P : Type} → ScanRecipe Q l P → TrailStack n l → BitStore → ℕ
  | _,_,.read _,_,_ => 0
  | _,_,@ScanRecipe.combine _ _ _ _ _ _ src _,F,d =>
    ∑ i, dispatchVisits n g x₀ (src i) F d
  | _,_,.any src,F,d => dispatchVisits n g x₀ src F d
  | _,_,.around _ src,F,d => dispatchVisits n g x₀ src F d
  | l,_,@ScanRecipe.split _ _ _ _ _ _ src sub,F,d =>
    if readLive n d then
      let r := Radius Q
      let a := (siteCode (3*r)).eval n g d
      let B := traceBlocks n g d r
      forkVisits n g d l r + (∑ j, dispatchVisits n g x₀ (src j) F d) +
        ∑ i : Fin B.length, ∑ z, ∑ t, dispatchVisits n g x₀ (sub z t)
          (stepStack g d F x₀ r (memberList B.toArray i)) (keepBits F a r (memberList B.toArray i))
    else 0

theorem different_lists_sum {X : Type} {s t : Finset X} {f g : X → ℕ}
    (e : s = t) (u : ∀ i, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ t, g i := by
  subst t
  exact sum_le_sum fun i _ => u i

theorem dispatch_visits (e : ShowsGraph g E) (s : Simple E) (x₀ : Fin n) (r : ScanRecipe Q l P)
    (H : PrefixRun E (3*Radius Q) l S) (F : TrailStack n l) (h : TracksTrail g H F)
    (cap : (l+rankDepth s H+1)*(3*Radius Q+2) ≤ b) :
    dispatchVisits n g x₀ r F (maskWord S) ≤ 24*tableRepeats s b r H := by
  classical
  induction r generalizing S with
  | read => exact Nat.zero_le _
  | combine src tab ih =>
    rw [dispatchVisits,tableRepeats,mul_sum]
    exact sum_le_sum fun i _ => ih i H F h cap
  | any src ih =>
    rw [dispatchVisits,tableRepeats]
    exact ih H F h cap
  | around d src ih =>
    rw [dispatchVisits,tableRepeats,mul_add]
    exact (ih H F h cap).trans (Nat.le_add_left _ _)
  | @split l P J fi de src sub old child =>
    rw [dispatchVisits,tableRepeats]
    simp only [read_live]
    split
    next m =>
      rw [mul_add,mul_add,mul_sum,mul_sum]
      apply Nat.add_le_add (Nat.add_le_add (fork_visits e s H m cap)
        (sum_le_sum fun j _ => old j H F h cap))
      let A := rankLayout E S (Radius Q)
      rw [trace_blocks e]
      have len : (plainBlocks A).length = A.blocks.length := List.length_map _
      unfold A at len
      rw [len]
      apply sum_le_sum; intro i _
      rw [member_list A i]
      rw [mul_sum]
      apply sum_le_sum; intro z _
      rw [mul_sum]
      refine different_lists_sum (by ext; simp) ?_
      intro t
      let U := AdvanceHistory s (rankPaths H A i) (piece_sub A i)
      have down : 1+rankDepth s U ≤ rankDepth s H := by
        conv => rhs; rw [rankDepth,ite_eq_left m]
        exact Nat.add_le_add_left (le_sup (f := fun i =>
          rankDepth s (AdvanceHistory s (rankPaths H A i) (piece_sub A i))) (mem_univ i)) _
      rw [keep_bits e h A i]
      exact child z t U _ (step_stack s h x₀ A i) ((Nat.mul_le_mul_right _ (by omega)).trans cap)
    exact Nat.zero_le _

end
end SparseFO
