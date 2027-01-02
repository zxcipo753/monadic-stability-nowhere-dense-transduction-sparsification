module
public import SparseFO.AddressTime

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {n Q l : ℕ} {E : Fin n → Fin n → Prop} {S : Finset (Fin n)}

/-- Include the ordering, the path tables for every distance through
b, and full scans of the global indices for each local vertex. -/
def siteVisits (E : Fin n → Fin n → Prop) (U : Finset (Fin n)) (Q b : ℕ) :=
  rankNode E U (Radius Q) + (∑ j ∈ range (b+1), tableAccess (rankLists E U) j) +
    (b+1)*((n+1)*U.card)

def graphPass (s : Simple E) (Q b : ℕ) :
    {l : ℕ} → {S : Finset (Fin n)} → PrefixRun E (3*Radius Q) l S → ℕ
  | _,S,H =>
    if S.Nonempty then
      let A := rankLayout E S (Radius Q)
      siteVisits E S Q b + ∑ i, (siteVisits E (ClusterPiece A i) Q b +
        graphPass s Q b (AdvanceHistory s (rankPaths H A i) (piece_sub A i)))
    else 0
termination_by _ S _ => S.card
decreasing_by exact rank_decrease _ _ _

theorem site_visits (E : Fin n → Fin n → Prop) (U : Finset (Fin n)) (Q b : ℕ) :
    siteVisits E U Q b ≤ (b+2)^2*(rankNode E U (Radius Q)+(n+1)*U.card) := by
  rw [siteVisits,mul_add]
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_right _ (by nlinarith [Nat.zero_le b]))
  apply (Nat.add_le_add_left (all_path_rows E U Q b) _).trans
  rw [← one_add_mul]
  exact Nat.mul_le_mul_right _ (by nlinarith [Nat.zero_le b])

theorem graph_pass {s : Simple E} {H : PrefixRun E (3*Radius Q) l S} {W : ℕ → ℕ}
    (t : RankedTree s (Radius Q) H W) (b : ℕ) :
    graphPass s Q b H ≤ (b+2)^2*(rankMeter s H+(n+1)*W 0) := by
  induction t with
  | empty =>
    rw [graphPass,ite_eq_right Finset.not_nonempty_empty]
    exact Nat.zero_le _
  | fork H m A p order pick V _ ih =>
    subst p A
    rw [graphPass,ite_eq_left m,rankMeter,ite_eq_left m]
    dsimp only
    apply (Nat.add_le_add (site_visits E _ Q b) (sum_le_sum (fun i _ =>
      Nat.add_le_add (site_visits E _ Q b) (ih i)))).trans
    simp only [LevelVolume,zero_add,pow_one,mul_add,mul_sum,sum_add_distrib]
    exact le_of_eq (by ac_rfl)

end
end SparseFO
