module
public import SparseFO.MappedOrder
public import SparseFO.InducedAccess

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {X Y : Type} (e : X ≃ Y) {R : X → X → Prop} {G : Y → Y → Prop}
    (g : ∀ i j, R i j ↔ G (e i) (e j))
include g

theorem mapped_ball (r : ℕ) (x y : X) :
    ClosedBall R r x y ↔ ClosedBall G r (e x) (e y) := by
  constructor
  · intro a
    exact within_mono (project_walk e (fun i j h => Or.inr ((g i j).mp h)) a) (fun _ _ => trivial)
  intro a
  have t : ∀ i j, G i j → e.symm i = e.symm j ∨ R (e.symm i) (e.symm j) := by
    intro i j h
    right
    simpa using (g (e.symm i) (e.symm j)).mpr (by simpa using h)
  have u := within_mono (project_walk e.symm t a) (fun _ _ => trivial)
  simpa [ClosedBall] using u

theorem mapped_blocks {r : ℕ} {l : List X} {B : List (List X)}
    (h : BallBlocks R r l B) : BallBlocks G r (l.map e) (B.map (List.map e)) := by
  induction h with
  | done => exact .done
  | step v a b B near stop _ ih =>
    rw [List.map_append,List.map_cons,List.map_cons,List.map_cons]
    apply BallBlocks.step _ _ _ _ _ _ ih
    · intro y m
      obtain ⟨x,t,rfl⟩ := List.mem_map.mp m
      exact (mapped_ball e g _ _ _).mp (near x t)
    cases b with
    | nil => exact id
    | cons x b => exact fun t => stop ((mapped_ball e g _ _ _).mpr t)

variable {n : ℕ} (E : Fin n → Fin n → Prop) (S : Finset (Fin n)) (r : ℕ)
omit g

theorem local_order :
    GreedyList (ClosedBall (InducedEdge E S) r) univ (fun _ => 1)
      ((graphLine (localLists E S) r).map (localNumbers S)) := by
  have eq (i j : Fin S.card) : localEdge E S i j ↔
      InducedEdge E S (localNumbers S i) (localNumbers S j) := Iff.rfl
  have t := mapped_order _ (mapped_ball _ eq r) (computed_line (local_lists E S) r).1
  rw [map_univ_equiv] at t
  exact t

def computedLayout : Layout E r S :=
  ⟨_,_,local_order E S r,mapped_blocks (localNumbers S) (fun _ _ => Iff.rfl)
    (computed_line (local_lists E S) r).2⟩

end
end SparseFO
