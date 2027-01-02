module
public import SparseFO.RankedPaths

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {n l r : ℕ} {E : Fin n → Fin n → Prop} {S : Finset (Fin n)}

/-- The two equalities at a fork require the order from the interval
algorithm, the greedy cuts, their first vertices, and the paths saved
in earlier adjacency tables. -/
inductive RankedTree (s : Simple E) (r : ℕ) :
    {l : ℕ} → {S : Finset (Fin n)} → PrefixRun E (3*r) l S → (ℕ → ℕ) → Prop where
  | empty {l : ℕ} (H : PrefixRun E (3*r) l ∅) : RankedTree s r H (fun _ => 0)
  | fork {l : ℕ} {S : Finset (Fin n)} (H : PrefixRun E (3*r) l S) (m : S.Nonempty)
      (A : Layout E r S) (p : ∀ i, PathChoice H (ClusterPiece A i))
      (order : A = rankLayout E S r) (pick : p = rankPaths H A)
      (W : BlockId A → ℕ → ℕ)
      (children : ∀ i, RankedTree s r (AdvanceHistory s (p i) (piece_sub A i)) (W i)) :
      RankedTree s r H (LevelVolume A W)

def rankVolume (s : Simple E) (r : ℕ) :
    ℕ → {l : ℕ} → {S : Finset (Fin n)} → PrefixRun E (3*r) l S → ℕ → ℕ
  | 0,_,_,_ => fun _ => 0
  | k+1,_,S,H =>
    if S.Nonempty then
      let A := rankLayout E S r
      LevelVolume A (fun i => rankVolume s r k
        (AdvanceHistory s (rankPaths H A i) (piece_sub A i)))
    else fun _ => 0

theorem rank_volume (s : Simple E) (H : PrefixRun E (3*r) l S) (k : ℕ) (a : S.card ≤ k) :
    RankedTree s r H (rankVolume s r k H) := by
  induction k generalizing S l with
  | zero =>
    obtain rfl := card_eq_zero.mp (Nat.eq_zero_of_le_zero a)
    rw [rankVolume]
    exact .empty _
  | succ k ih =>
    rw [rankVolume]
    split
    next m =>
      let A := rankLayout E S r
      apply RankedTree.fork H m A (rankPaths H A) rfl rfl
      intro i
      apply ih
      have w := card_le_card (piece_sub A i)
      have t := next_size (rankPaths H A i)
      omega
    next z =>
      obtain rfl := not_nonempty_iff_eq_empty.mp z
      exact .empty _

theorem rank_size {s : Simple E} {H : PrefixRun E (3*r) l S} {W : ℕ → ℕ}
    (t : RankedTree s r H W) : VolumeTree s r H W := by
  induction t with
  | empty => exact .empty _
  | fork H m A p _ _ W _ ih => exact .fork H m A p W ih

end
end SparseFO
