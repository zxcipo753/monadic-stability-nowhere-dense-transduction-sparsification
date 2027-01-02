module
public import SparseFO.BlockOverlap

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

/-- The order and blocks use only the graph. Every execution of these
rules has the same uniform guarantee, including on all subgraphs. -/
theorem ball_cover {K : ∀ X : Type, (X → X → Prop) → Prop} (nd : NowhereDense K)
    (r : ℕ) {ε : ℝ} (eps : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (X : Type) [Fintype X] (G : X → X → Prop), SubgraphFamily K X G →
      Simple G →
      (∃ l B, GreedyList (ClosedBall G r) univ (fun _ => 1) l ∧ BallBlocks G r l B) ∧
      ∀ l B, GreedyList (ClosedBall G r) univ (fun _ => 1) l → BallBlocks G r l B →
        (B.flatten.Nodup ∧ B.flatten.toFinset = univ) ∧
        (∀ x, ∃ a ∈ B, ∀ z, ClosedBall G r x z → Enlarged G r a z) ∧
        (∀ a ∈ B, ∃ v ∈ a, ∀ z, Enlarged G r a z → ClosedBall G (3*r) v z) ∧
        ∀ z, (BlockLoadAt G r B z : ℝ) ≤ D * ((Fintype.card X : ℝ)+1)^ε := by
  obtain ⟨C,nn,h⟩ := low_crossing nd r eps
  refine ⟨2*C,by positivity,?_⟩
  intro X _ G m s
  constructor
  · obtain ⟨l,g⟩ := greedy_exists (ClosedBall G r) univ (fun _ => 1)
    obtain ⟨B,b⟩ := blocks_exist G r l
    exact ⟨l,B,g,b⟩
  intro l B g b
  have ls := greedy_list g
  refine ⟨by rw [blocks_partition b]; exact ls,fun x =>
    block_cover b x (List.mem_toFinset.mp (by rw [ls.2]; exact mem_univ _)),block_radius b,?_⟩
  intro z
  have a := (Nat.le_add_right _ _).trans (overlap_bit s b z)
  rw [mul_assoc]
  exact le_trans (by exact_mod_cast a) (mul_le_mul_of_nonneg_left (h X G m s _ _ g z) (by norm_num))

end
end SparseFO
