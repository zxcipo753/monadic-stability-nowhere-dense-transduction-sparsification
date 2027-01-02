module
public import SparseFO.RankedBoard

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {n l r : ℕ} {E : Fin n → Fin n → Prop} {S : Finset (Fin n)}

def rankMeter (s : Simple E) {r : ℕ} :
    {l : ℕ} → {S : Finset (Fin n)} → PrefixRun E (3*r) l S → ℕ
  | _,S,H =>
    if S.Nonempty then
      let A := rankLayout E S r
      rankNode E S r + ∑ i, (rankNode E (ClusterPiece A i) r +
        rankMeter s (AdvanceHistory s (rankPaths H A i) (piece_sub A i)))
    else 0
termination_by _ S _ => S.card
decreasing_by exact rank_decrease _ _ _

theorem rank_meter {s : Simple E} {H : PrefixRun E (3*r) l S} {W : ℕ → ℕ}
    (t : RankedTree s r H W) : RankAccess s r H W (rankMeter s H) := by
  induction t with
  | empty H =>
    rw [rankMeter,ite_eq_right Finset.not_nonempty_empty]
    exact .empty H
  | fork H m A p order pick V _ ih =>
    subst p A
    rw [rankMeter,ite_eq_left m]
    exact .fork H m _ _ rfl rfl V _ ih

theorem radius_positive (q : ℕ) : 0 < Radius q := (span_pos q).trans_le (span_radius q)

theorem all_path_rows (E : Fin n → Fin n → Prop) (S : Finset (Fin n))
    (Q b : ℕ) :
    ∑ j ∈ range (b+1), tableAccess (rankLists E S) j ≤
      (b+1)^2 * rankNode E S (Radius Q) := by
  let A := rankLists E S
  let r := Radius Q
  have p : 0 < r := radius_positive _
  have le : tableAccess A r ≤ rankNode E S r := by
    unfold rankNode rankAccess
    dsimp only [A]
    omega
  have h (j) (m : j ∈ range (b+1)) :
      tableAccess A j ≤ (b+1)*rankNode E S r := by
    apply le_trans _ (Nat.mul_le_mul_left _ le)
    rw [tableAccess,tableAccess,mul_left_comm (b+1)]
    apply Nat.mul_le_mul_left
    rw [rowAccess,rowAccess,mul_add (b+1),← mul_assoc]
    exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.succ_pos b))
      (Nat.mul_le_mul_right _ ((mem_range.mp m).le.trans (Nat.le_mul_of_pos_right _ p)))
  refine (sum_le_sum h).trans ?_
  simp [sq,mul_assoc,r]

end
end SparseFO
