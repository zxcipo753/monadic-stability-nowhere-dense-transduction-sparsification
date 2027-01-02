module
public import SparseFO.OrderAccess
public import SparseFO.OrderedCalls

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {n l r : ℕ} {E : Fin n → Fin n → Prop} {S : Finset (Fin n)}

/-- Every nonempty call installs its own distances and the distances
inside each intact cluster before descending to the residual graph.
Allow the cost of ordering each intact cluster as well, even if this
extra order is never requested. -/
inductive AccessTree (s : Simple E) (r : ℕ) :
    {l : ℕ} → {S : Finset (Fin n)} → PrefixRun E (3*r) l S → (ℕ → ℕ) → ℕ → Prop where
  | empty {l : ℕ} (H : PrefixRun E (3*r) l ∅) : AccessTree s r H (fun _ => 0) 0
  | fork {l : ℕ} {S : Finset (Fin n)} (H : PrefixRun E (3*r) l S) (m : S.Nonempty)
      (A : Layout E r S) (p : ∀ i, PathChoice H (ClusterPiece A i))
      (order : A = computedLayout E S r) (pick : p = chosenPaths H A)
      (W : BlockId A → ℕ → ℕ) (v : BlockId A → ℕ)
      (children : ∀ i, AccessTree s r (AdvanceHistory s (p i) (piece_sub A i)) (W i) (v i)) :
      AccessTree s r H (LevelVolume A W)
        (nodeAccess E S r + ∑ i, (nodeAccess E (ClusterPiece A i) r+v i))

variable {H : PrefixRun E (3*r) l S} {s : Simple E} {W : ℕ → ℕ} {v : ℕ}

theorem access_tree (t : OrderedTree s r H W) : ∃ v, AccessTree s r H W v := by
  induction t with
  | empty => exact ⟨_,.empty _⟩
  | fork H m A p order pick W _ ih =>
    choose v g using ih
    exact ⟨_,.fork H m A p order pick W v g⟩

theorem access_mass (t : AccessTree s r H W v) : VolumeTree s r H W := by
  induction t with
  | empty => exact .empty _
  | fork H m A p _ _ W v _ ih => exact .fork H m A p W ih

theorem access_sum {C : ℝ} (b : ∀ U, (nodeAccess E U r : ℝ) ≤ C*(U.card:ℝ)^2)
    (t : AccessTree s r H W v) : (v:ℝ) ≤ C * W 1 := by
  induction t with
  | empty => simp
  | fork H m A p _ _ W v _ ih =>
    unfold LevelVolume
    push_cast
    rw [mul_add,mul_sum]
    apply add_le_add (b _)
    apply sum_le_sum
    intro i _
    rw [mul_add]
    exact add_le_add (b _) (ih i)

variable {K : ∀ X : Type, (X → X → Prop) → Prop}

theorem preprocessing_access (nd : NowhereDense K) (r : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → ∀ s : Simple E,
      ∀ W v, AccessTree s r (FreshRun E (3*r) univ) W v →
        (v:ℝ) ≤ C*((n:ℝ)+1)^(2+ε) := by
  obtain ⟨A,a,b⟩ := node_access nd r (half_pos p)
  obtain ⟨D,d,c⟩ := recursive_sizes nd r (half_pos p)
  refine ⟨A*D,by positivity,?_⟩
  intro n E mem s W v t
  have u := (c _ E mem s).2 W (access_mass t) 1
  rw [Fintype.card_fin,Nat.cast_one,show (1:ℝ)+1 = 2 by norm_num] at u
  apply (access_sum (b n E mem s) t).trans
  apply (mul_le_mul_of_nonneg_left u (by positivity)).trans
  rw [show (2:ℝ)+ε = ε/2+(2+ε/2) by ring,Real.rpow_add (by positivity) (ε/2) (2+ε/2)]
  exact le_of_eq (by ring)

end
end SparseFO
