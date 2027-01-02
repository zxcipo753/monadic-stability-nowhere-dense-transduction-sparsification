module
public import SparseFO.TrailAccounting

@[expose] public section
open Function Finset
namespace SparseFO
noncomputable section
variable {n l k r b Q : ℕ} {S : Finset (Fin n)} {g : BitStore} {E : Fin n → Fin n → Prop}

def walkVisits (g : BitStore) (r : ℕ) :
    ℕ → {l : ℕ} → TrailStack n l → BitStore → ℕ
  | 0,_,_,_ => 1
  | k+1,l,F,d =>
    n+1 + if readLive n d then
      let a := (siteCode (3*r)).eval n g d
      let B := traceBlocks n g d r
      (siteCode (3*r)).steps n g d + 1 +
        (listOrderVisits n g d r + (B.map (memberScans n)).sum) +
        (B.map fun v =>
          match v.head? with
          | none => 1
          | some x =>
            let G := Fin.lastCases (motive := fun _ => Footprint n) ⟨x,a⟩ F
            historyScans n l r + walkVisits g r k G (keepBits F a r v)).sum
    else 0

theorem site_monotone (e : ShowsGraph g E) (S : Finset (Fin n)) {r b : ℕ} (h : r ≤ b) :
    (siteCode r).steps n g (maskWord S) ≤ (siteCode b).steps n g (maskWord S) := by
  rw [siteCode,siteCode,site_ticks e (mask_word S),site_ticks e (mask_word S)]
  apply Nat.add_le_add_left
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ h)) _)
    (sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h)))

theorem walk_visits (e : ShowsGraph g E) (s : Simple E)
    (H : PrefixRun E (3*Radius Q) l S) (F : TrailStack n l)
    (u : TracksTrail g H F) (size : S.card ≤ k)
    (cap : (l+rankDepth s H+1)*(3*Radius Q+2) ≤ b) :
    walkVisits g (Radius Q) k F (maskWord S) ≤ n+1+32*graphPass s Q b H := by
  classical
  induction k generalizing l S with
  | zero => rw [walkVisits]; omega
  | succ k ih =>
    rw [walkVisits,graphPass]
    simp only [read_live]
    split
    next m =>
      apply Nat.add_le_add_left
      let A := rankLayout E S (Radius Q)
      have rb : 3*Radius Q ≤ b := by
        have : 3*Radius Q+2 ≤ (l+rankDepth s H+1)*(3*Radius Q+2) :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
      have lb := (Nat.mul_le_mul_right _ (show l ≤ l+rankDepth s H+1 by omega)).trans cap
      have node := order_visits e m Q b
      have start := (Nat.succ_le_succ (site_monotone e S rb)).trans (site_price e m Q b)
      have branch (i : BlockId A) :
          let U := AdvanceHistory s (rankPaths H A i) (piece_sub A i)
          let V := Fin.lastCases (motive := fun _ => Footprint n)
            ⟨(headVertex A i).val,(siteCode (3*Radius Q)).eval n g (maskWord S)⟩ F
          historyScans n l (Radius Q) + walkVisits g (Radius Q) k V
            (maskWord (NextSet (rankPaths H A i))) ≤
          32*(siteVisits E (ClusterPiece A i) Q b + graphPass s Q b U) := by
        intro U V
        have z : 1+rankDepth s U ≤ rankDepth s H := by
          conv => rhs; rw [rankDepth,ite_eq_left m]
          exact Nat.add_le_add_left (le_sup (f := fun i =>
            rankDepth s (AdvanceHistory s (rankPaths H A i) (piece_sub A i))) (mem_univ i)) _
        have t := ih U V (push_tracks s u A i) (by have := rank_decrease H A i; omega)
          ((Nat.mul_le_mul_right _ (by omega : l+1+rankDepth s U+1 ≤ l+rankDepth s H+1)).trans cap)
        have j := history_scans (E := E) (S := ClusterPiece A i)
          ⟨_,(head_vertex A i).1⟩ lb
        omega
      rw [mul_add,mul_sum]
      apply Nat.add_le_add (by omega)
      rw [trace_blocks e,plain_blocks,List.map_map,mapped_tally]
      apply sum_le_sum
      intro i _
      simp only [comp_apply,plain_head,keep_bits e u]
      exact branch i
    simp

def graphWalkVisits (n : ℕ) (g : BitStore) (r : ℕ) :=
  n+1+walkVisits g r n (n := n) (l := 0) Fin.elim0 (bitRow fun _ : Fin n => true)

theorem graph_walk_visits (e : ShowsGraph g E) (s : Simple E) {P : Type}
    (p : GraphQuestion P k) :
    graphWalkVisits n g (Radius (emitQuestion p).1) ≤ 32 * materialize p (fun _ => 0) s := by
  let Q := (emitQuestion p).1
  let H := FreshRun E (3*Radius Q) univ
  let b := callWidth p (fun _ => 0) (rankDepth s H)
  have w : (0+rankDepth s H+1)*(3*Radius Q+2) ≤ b-2 := by
    rw [zero_add]
    simp only [b,Q,callWidth]
    omega
  have t := walk_visits e s H Fin.elim0 (fun i => i.elim0) (by simp : (univ : Finset (Fin n)).card ≤ n) w
  have v : bitRow (fun _ : Fin n => true) = maskWord univ := bit_row (by simp)
  rw [graphWalkVisits,v]
  have j : 1 ≤ b^2 := Nat.one_le_pow _ _ (by have := width_room p (fun _ => 0) (rankDepth s H); unfold b; omega)
  let z := rowPositions s ((emitQuestion p).2 (rankDepth s H)) H
  have a : n+1 ≤ b^2*((n+1)*(z+1)) := (Nat.le_mul_of_pos_right (n+1) (Nat.succ_pos z)).trans
    (Nat.le_mul_of_pos_left _ j)
  change n+1+walkVisits g (Radius Q) n (l := 0) (n := n) Fin.elim0 (maskWord univ) ≤
    32*(0+graphPass s Q (b-2) H + _ + b^2*((n+1)*(z+1)))
  omega

end
end SparseFO
