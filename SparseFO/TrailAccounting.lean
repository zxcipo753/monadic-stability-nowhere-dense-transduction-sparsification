module
public import SparseFO.MaskJourney
public import SparseFO.TrailRouting

@[expose] public section
open Function Finset
namespace SparseFO
variable {n l k r b Q : ℕ} {S : Finset (Fin n)} {g : BitStore} {E : Fin n → Fin n → Prop}

theorem blocks_size (A : Layout E r S) : A.blocks.flatten.length = S.card := by
  classical
  let _ : DecidableEq ↥S := fun _ _ => Classical.propDecidable _
  rw [blocks_partition A.cut]
  have t := greedy_list A.order
  have eq := congrArg Finset.card t.2
  simpa only [List.toFinset_card_of_nodup t.1,card_univ,Fintype.card_coe] using eq

theorem mapped_tally {m : ℕ} (f : Fin m → ℕ) :
    ((List.finRange m).map f).sum = ∑ i, f i := by
  have h : (List.finRange m).toFinset = univ := by ext; simp
  rw [← List.sum_toFinset _ (List.nodup_finRange m),h]

theorem blocks_sum (A : Layout E r S) :
    (∑ i : BlockId A, (A.blocks.get i).length) = S.card := by
  rw [← blocks_size A,List.length_flatten]
  have h : A.blocks = (List.finRange A.blocks.length).map A.blocks.get := by
    apply List.ext_getElem
    · simp
    intro i h t
    simp
  conv => rhs; rw [h,List.map_map]
  exact (mapped_tally _).symm

/-- Scans over the block, once per ambient name. Each occurrence
can be visited by the membership, routing and mask writing passes. -/
def memberScans (n : ℕ) (v : List (Fin n)) := (n+1)*(4*v.length)

theorem member_scans (A : Layout E r S) :
    ((plainBlocks A).map (memberScans n)).sum = 4*((n+1)*S.card) := by
  rw [plain_blocks,List.map_map,mapped_tally]
  simp only [comp_apply,memberScans,List.length_map,← Finset.mul_sum,blocks_sum]
  ring

/-- At a block, allow a scan over each earlier path, including its
end, and over all padded deletion addresses, for each global name.
The paths are stored as lists, addressed through the history vector. -/
def historyScans (n l r : ℕ) :=
  (n+1)*(6+4*(l*(3*r+2))+2*(1+l*(3*r+1)))

theorem history_scans (a : S.Nonempty) (cap : l*(3*Radius Q+2) ≤ b) :
    historyScans n l (Radius Q) + (n+1) ≤ 10 * siteVisits E S Q b := by
  have u := Nat.mul_le_mul_left (n+1) (show
    6+4*(l*(3*Radius Q+2))+2*(1+l*(3*Radius Q+1))+1 ≤ 10*(b+1) by
      have := Nat.mul_le_mul_left l (show 3*Radius Q+1 ≤ 3*Radius Q+2 by omega)
      omega)
  rw [historyScans]
  rw [show ∀ x y : ℕ, x*y+x = x*(y+1) by intros; ring]
  apply u.trans
  rw [mul_left_comm,mul_comm (n+1)]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left (b+1)
    (Nat.le_mul_of_pos_right _ (card_pos.mpr a))).trans (Nat.le_add_left _ _))

noncomputable section

def listOrderVisits (n : ℕ) (g d : BitStore) (r : ℕ) :=
  let v := MaskOp.eval n d (.read 0)
  let m := (pickNames v).length
  let A := (makeLists g (forwardNames v) m).get
  orderAccess A r + tableAccess A r + tableAccess A (2*r) + m^2 + (m+1)*(n+1)

theorem order_visits (e : ShowsGraph g E) (a : S.Nonempty) (Q b : ℕ) :
    listOrderVisits n g (maskWord S) (Radius Q) +
      ((traceBlocks n g (maskWord S) (Radius Q)).map (memberScans n)).sum ≤
    8*siteVisits E S Q b := by
  dsimp only [listOrderVisits]
  rw [pick_length (mask_word S),mask_lists e (mask_word S),trace_blocks e,member_scans,
    siteVisits,rankNode,rankAccess]
  have v : n+1 ≤ (n+1)*S.card := Nat.le_mul_of_pos_right _ (card_pos.mpr a)
  have : (n+1)*S.card ≤ (b+1)*((n+1)*S.card) := Nat.le_mul_of_pos_left _ (by omega)
  rw [mul_comm (S.card+1),mul_add (n+1) S.card 1,mul_one]
  omega

end
end SparseFO
