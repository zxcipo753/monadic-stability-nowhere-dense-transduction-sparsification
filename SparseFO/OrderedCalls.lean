module
public import SparseFO.ChosenCenters

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {n l r : ℕ} {E : Fin n → Fin n → Prop} {S : Finset (Fin n)}

/-- The two equalities at a fork require the order from the interval
algorithm, the greedy cuts, their first vertices, and the paths saved
in earlier adjacency tables. -/
inductive OrderedTree (s : Simple E) (r : ℕ) :
    {l : ℕ} → {S : Finset (Fin n)} → PrefixRun E (3*r) l S → (ℕ → ℕ) → Prop where
  | empty {l : ℕ} (H : PrefixRun E (3*r) l ∅) : OrderedTree s r H (fun _ => 0)
  | fork {l : ℕ} {S : Finset (Fin n)} (H : PrefixRun E (3*r) l S) (m : S.Nonempty)
      (A : Layout E r S) (p : ∀ i, PathChoice H (ClusterPiece A i))
      (order : A = computedLayout E S r) (pick : p = chosenPaths H A)
      (W : BlockId A → ℕ → ℕ)
      (children : ∀ i, OrderedTree s r (AdvanceHistory s (p i) (piece_sub A i)) (W i)) :
      OrderedTree s r H (LevelVolume A W)

def orderedVolume (s : Simple E) (r : ℕ) :
    ℕ → {l : ℕ} → {S : Finset (Fin n)} → PrefixRun E (3*r) l S → ℕ → ℕ
  | 0,_,_,_ => fun _ => 0
  | k+1,_,S,H =>
    if S.Nonempty then
      let A := computedLayout E S r
      LevelVolume A (fun i => orderedVolume s r k
        (AdvanceHistory s (chosenPaths H A i) (piece_sub A i)))
    else fun _ => 0

theorem ordered_volume (s : Simple E) (H : PrefixRun E (3*r) l S) (k : ℕ) (a : S.card ≤ k) :
    OrderedTree s r H (orderedVolume s r k H) := by
  induction k generalizing S l with
  | zero =>
    obtain rfl := card_eq_zero.mp (Nat.eq_zero_of_le_zero a)
    rw [orderedVolume]
    exact .empty _
  | succ k ih =>
    rw [orderedVolume]
    split
    next m =>
      let A := computedLayout E S r
      apply OrderedTree.fork H m A (chosenPaths H A) rfl rfl
      intro i
      apply ih
      have w := card_le_card (piece_sub A i)
      have t := next_size (chosenPaths H A i)
      omega
    next z =>
      obtain rfl := not_nonempty_iff_eq_empty.mp z
      exact .empty _

theorem ordered_size {s : Simple E} {H : PrefixRun E (3*r) l S} {W : ℕ → ℕ}
    (t : OrderedTree s r H W) : VolumeTree s r H W := by
  induction t with
  | empty => exact .empty _
  | fork H m A p _ _ W _ ih => exact .fork H m A p W ih

theorem same_ordered_size {s : Simple E} {H : PrefixRun E (3*r) l S} {W : ℕ → ℕ}
    (t : OrderedTree s r H W) (k : ℕ) (a : S.card ≤ k) : W = orderedVolume s r k H := by
  induction t generalizing k with
  | empty => cases k <;> simp [orderedVolume]
  | @fork l S H m A p order pick W _ ih =>
    subst p A
    cases k with
    | zero => exact ((card_pos.mpr m).not_ge a).elim
    | succ k =>
      rw [orderedVolume,ite_eq_left m]
      apply congrArg (LevelVolume _)
      funext i
      apply ih
      have w := card_le_card (piece_sub (computedLayout E S r) i)
      have t := next_size (chosenPaths H (computedLayout E S r) i)
      omega

end
end SparseFO
