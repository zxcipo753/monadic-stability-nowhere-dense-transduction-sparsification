module
public import SparseFO.RankedTree

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {n l r : ℕ} {E : Fin n → Fin n → Prop} {S : Finset (Fin n)}
    (s : Simple E) (H : PrefixRun E (3*r) l S)

theorem rank_decrease (A : Layout E r S) (j : BlockId A) :
    (NextSet (rankPaths H A j)).card < S.card :=
  (next_size _).trans_le (card_le_card (piece_sub A j))

/-- Measured in the fixed history computed from this graph alone. -/
def rankDepth (s : Simple E) {r : ℕ} :
    {l : ℕ} → {S : Finset (Fin n)} → PrefixRun E (3*r) l S → ℕ
  | _,S,H =>
    if S.Nonempty then
      let A := rankLayout E S r
      1 + univ.sup fun j => rankDepth s
        (AdvanceHistory s (rankPaths H A j) (piece_sub A j))
    else 0
termination_by _ S _ => S.card
decreasing_by exact rank_decrease _ _ _

theorem rank_zero (t : rankDepth s H ≤ 0) : S = ∅ := by
  rcases S.eq_empty_or_nonempty with z|m
  · exact z
  rw [rankDepth,ite_eq_left m] at t
  dsimp only at t
  omega

theorem rank_down {h : ℕ} (t : rankDepth s H ≤ h+1) (m : S.Nonempty)
    (A : Layout E r S) (p : ∀ j, PathChoice H (ClusterPiece A j))
    (ord : A = rankLayout E S r) (pick : p = rankPaths H A) (j : BlockId A) :
    rankDepth s (AdvanceHistory s (p j) (piece_sub A j)) ≤ h := by
  subst p A
  rw [rankDepth,ite_eq_left m] at t
  apply le_trans (le_sup (f := fun j => rankDepth s (AdvanceHistory s
    (rankPaths H (rankLayout E S r) j) (piece_sub (rankLayout E S r) j))) (mem_univ j))
  dsimp only at t
  omega

theorem rank_limit {h : ℕ} (bound : ∀ i, DeletionRun E (3*r) i → i ≤ l+h) :
    rankDepth s H ≤ h := by
  induction h generalizing l S with
  | zero =>
    rw [rankDepth]
    split
    next m =>
      let A := rankLayout E S r
      obtain ⟨x,hx⟩ := m
      obtain ⟨j,_⟩ := layout_covers A ⟨x,hx⟩
      have g := bound _ (AdvanceHistory s (rankPaths H A j) (piece_sub A j)).past
      omega
    exact le_rfl
  | succ h ih =>
    rw [rankDepth]
    split
    · rw [Nat.add_comm]
      apply Nat.succ_le_succ
      apply Finset.sup_le
      exact fun j _ => ih _ (fun i v => (bound i v).trans (by omega))
    exact Nat.zero_le _

end
end SparseFO
