module
public import SparseFO.DeletionHistory

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X : Type} {G : X → X → Prop} {S : Finset X} {r n : ℕ}

def LevelVolume (A : Layout G r S) (W : BlockId A → ℕ → ℕ) (p : ℕ) :=
  S.card^(p+1) + ∑ i, ((ClusterPiece A i).card^(p+1) + W i p)

/-- Entry p counts the sum of sizes to power p+1. Each intact cluster
and each residual node is charged separately, including the root. -/
inductive VolumeTree (s : Simple G) (r : ℕ) :
    {n : ℕ} → {S : Finset X} → PrefixRun G (3*r) n S → (ℕ → ℕ) → Prop where
  | empty {n : ℕ} (H : PrefixRun G (3*r) n ∅) : VolumeTree s r H (fun _ => 0)
  | fork {n : ℕ} {S : Finset X} (H : PrefixRun G (3*r) n S) (m : S.Nonempty)
      (A : Layout G r S) (p : ∀ i, PathChoice H (ClusterPiece A i))
      (W : BlockId A → ℕ → ℕ)
      (children : ∀ i, VolumeTree s r (AdvanceHistory s (p i) (piece_sub A i)) (W i)) :
      VolumeTree s r H (LevelVolume A W)

theorem volume_exists (s : Simple G) (H : PrefixRun G (3*r) n S) :
    ∃ W, VolumeTree s r H W := by
  induction S using Finset.strongInductionOn generalizing n with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with eq|m
    · subst S
      exact ⟨_,.empty H⟩
    obtain ⟨A⟩ := layout_exists G r S
    let p := fun i => Classical.choice (paths_exist H A i)
    have step (i : BlockId A) : NextSet (p i) ⊂ S := by
      have u := piece_sub A i
      exact ⟨sdiff_subset.trans u,fun t => (next_size (p i)).not_ge (card_le_card (u.trans t))⟩
    choose W g using fun i => ih _ (step i) (AdvanceHistory s (p i) (piece_sub A i))
    exact ⟨_,.fork H m A p W g⟩

def VolumeSlope (G : X → X → Prop) (r : ℕ) (D : ℝ) :=
  ∀ S : Finset X, ∀ A : Layout G r S,
    (∑ i, ((ClusterPiece A i).card : ℝ)) ≤ (S.card : ℝ)*D

theorem volume_slope {K : ∀ X : Type, (X → X → Prop) → Prop} (nd : NowhereDense K)
    (r : ℕ) {δ : ℝ} (pos : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : Type) [Fintype X] (G : X → X → Prop), K X G → Simple G →
      VolumeSlope G r (C*((Fintype.card X : ℝ)+1)^δ) := by
  obtain ⟨C,nn,b⟩ := ball_cover nd r pos
  refine ⟨C,nn,?_⟩
  intro X _ G m s S A
  have u : SubgraphFamily K ↥S (InducedEdge G S) :=
    ⟨X,G,⟨Subtype.val,Subtype.val_injective⟩,m,fun _ _ e => e⟩
  have e : Simple (InducedEdge G S) :=
    ⟨fun _ => s.1 _, fun _ _ => s.2 _ _⟩
  have h := ((b _ _ u e).2 _ _ A.order A.cut).2.2.2
  have size : (Fintype.card ↥S : ℝ) ≤ (Fintype.card X : ℝ) := by
    rw [Fintype.card_coe]
    exact_mod_cast card_le_univ S
  rw [← Nat.cast_sum,piece_sum,Nat.cast_sum]
  refine le_trans (sum_le_sum (fun z _ => (h z).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (add_le_add_left size 1) pos.le) nn))) ?_
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_coe]

end
end SparseFO
