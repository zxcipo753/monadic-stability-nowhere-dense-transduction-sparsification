module
public import SparseFO.RankedLists

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {n : ℕ} (E : Fin n → Fin n → Prop) (S : Finset (Fin n)) (r : ℕ)

theorem rank_vertex_order :
    GreedyList (ClosedBall (InducedEdge E S) r) univ (fun _ => 1)
      ((graphLine (rankLists E S) r).map (rankNumbers S)) := by
  have eq (i j : Fin S.card) : rankEdge E S i j ↔
      InducedEdge E S (rankNumbers S i) (rankNumbers S j) := Iff.rfl
  have t := mapped_order _ (mapped_ball _ eq r) (computed_line (rank_lists E S) r).1
  rw [map_univ_equiv] at t
  exact t

def rankLayout : Layout E r S :=
  ⟨_,_,rank_vertex_order E S r,mapped_blocks (rankNumbers S) (fun _ _ => Iff.rfl)
    (computed_line (rank_lists E S) r).2⟩

end
end SparseFO
