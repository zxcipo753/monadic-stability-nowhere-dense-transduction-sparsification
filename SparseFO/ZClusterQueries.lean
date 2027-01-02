module
public import SparseFO.ZChildQuantifiers

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {P : Type} {G : Canvas P} {q n i : ℕ} {F : GTest P}
    {S : Finset G.X} {H : PrefixRun G.E (3*Radius q) n S}

/-- The same child's unary test works at all surviving positions of
this cluster. Each exceptional answer uses a test with no free variable. -/
def ResidualQueries (G : Canvas P) (q i : ℕ) (C D : Finset G.X) (F : GTest P) :=
  let W := childCanvas G (· ∈ C) D
  (∃ T, Budget (InputInk (G.X → Prop)) q {i} T ∧ LocalForm q {i} (Full T) ∧
    ∀ y : G.X, Full T W (fun _ => y) ↔ F G (· ∈ C) (fun _ => y)) ∧
  ∀ y ∈ C ∩ D, ∃ T, Budget (InputInk (G.X → Prop)) q ∅ T ∧ LocalForm q ∅ (Full T) ∧
    ∀ a, Full T W a ↔ F G (· ∈ C) (fun _ => y)

theorem residual_queries (b : Budget (Available P q) q {i} F) (G : Canvas P) (C D : Finset G.X) :
    ResidualQueries G q i C D F := by
  constructor
  · have u := delete_translation b G (· ∈ C) D (fun _ => none)
    rw [show freeAfter (fun _ => (none : Option G.X)) {i} = {i} by simp [freeAfter]] at u
    obtain ⟨T,h,e⟩ := u
    exact ⟨T,h,localization h,fun y => e (fun _ => y)⟩
  intro y _
  have u := delete_translation b G (· ∈ C) D (fun _ => some y)
  rw [show freeAfter (fun _ => some y) {i} = ∅ by simp [freeAfter]] at u
  obtain ⟨T,h,e⟩ := u
  exact ⟨T,h,localization h,e⟩

/-- Store the block-to-child association independently of every marking.
Only the values of the test and the frozen columns change. -/
theorem cluster_queries (A : Layout G.E (Radius q) S)
    (paths : ∀ j, PathChoice H (ClusterPiece A j)) (live : G.live = (· ∈ S)) :
    ∃ route : ↥S → BlockId A,
      (∀ j, (NextSet (paths j)).card < S.card ∧
        (ClusterPiece A j ∩ Cleared (paths j)).card ≤ 1+n*(3*Radius q+1) ∧
        (childCanvas G (· ∈ ClusterPiece A j) (Cleared (paths j))).live =
          fun x => x ∈ NextSet (paths j)) ∧
      ∀ i F, Budget (Available P q) q {i} F → LocalAt q {i} F →
        (∀ j, ResidualQueries G q i (ClusterPiece A j) (Cleared (paths j)) F) ∧
        ∀ x : ↥S, F G (· ∈ ClusterPiece A (route x)) (fun _ => x.val) ↔
          Full F G (fun _ => x.val) := by
  choose route hit using layout_covers A
  refine ⟨route,?_,?_⟩
  · intro j
    exact ⟨(next_size (paths j)).trans_le (card_le_card (piece_sub A j)),
      (card_le_card inter_subset_right).trans (cleared_bound (paths j)),
      funext fun x => propext mem_sdiff.symm⟩
  intro i F b l
  refine ⟨fun j => residual_queries b G _ _,fun x => ?_⟩
  apply local_query b l G (fun _ => x.val) _ _ (fun _ _ => rfl)
  · rw [live]; exact fun _ => @piece_sub _ _ _ _ A (route x) _
  · intro _ _ y p; rw [live] at p; exact hit x y p
  intro _ _; rw [live]; exact x.property

end
end SparseFO
