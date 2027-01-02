module
public import SparseFO.RankedBoard

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {n k : ℕ} {C T : Finset (Fin n)}

def matrixLists (bits : Fin n → Fin n → Bool) (S : Finset (Fin n)) : AdjLists S.card :=
  fun j => (List.finRange S.card).filter fun i => bits (rankNumbers S i).val (rankNumbers S j).val

def matrixGraph (bits : Fin n → Fin n → Bool) : Fin n → Fin n → Prop :=
  fun x y => bits x y = true

theorem matrix_lists (bits : Fin n → Fin n → Bool) (S : Finset (Fin n)) :
    matrixLists bits S = rankLists (matrixGraph bits) S := by
  funext j
  unfold matrixLists rankLists
  congr 1
  funext i
  rw [Bool.eq_iff_iff,decide_eq_true_eq]
  rfl

def rankBall (E : Fin n → Fin n → Prop) (S : Finset (Fin n)) (r : ℕ) (x y : Fin n) : Bool :=
  if h : x ∈ S ∧ y ∈ S then
    ballBits (rankLists E S) r ((rankNumbers S).symm ⟨x,h.1⟩) ((rankNumbers S).symm ⟨y,h.2⟩)
  else false

theorem rank_ball (E : Fin n → Fin n → Prop) (S : Finset (Fin n)) (r : ℕ) :
    rankBall E S r = fun x y => decide (Within E (· ∈ S) x r y) := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  let e := rankNumbers S
  have eq (i j : Fin S.card) : rankEdge E S i j ↔ InducedEdge E S (e i) (e j) := Iff.rfl
  have bit : BitRelation (ballBits (rankLists E S) r) = ClosedBall (rankEdge E S) r :=
    ball_bits (rank_lists E S) r
  constructor
  · intro a
    rw [rankBall] at a
    split at a
    next h =>
      let i := e.symm ⟨x,h.1⟩
      let j := e.symm ⟨y,h.2⟩
      change BitRelation _ i j at a
      rw [bit] at a
      have w : ClosedBall (InducedEdge E S) r ⟨x,h.1⟩ ⟨y,h.2⟩ := by
        simpa [i,j] using (mapped_ball e eq r i j).mp a
      have u := project_walk (R := E) Subtype.val (fun _ _ t => Or.inr t) w
      exact within_mono u (by rintro _ ⟨z,_,rfl⟩; exact z.property)
    contradiction
  intro a
  obtain ⟨u,v,rfl,rfl,w⟩ := live_path a
  rw [rankBall,dite_eq_left (And.intro u.property v.property)]
  change BitRelation _ (e.symm u) (e.symm v)
  rw [bit]
  exact (mapped_ball e eq r _ _).mpr (by simpa using w)

def rankBlock (E : Fin n → Fin n → Prop) (d : CutNames C T k) : BlockData n k :=
  ⟨C,T,d.point,fun x y => decide (E x y),rankBall E C⟩

theorem rank_block (E : Fin n → Fin n → Prop) (d : CutNames C T k) :
    rankBlock E d = blockData E d := by
  have t : rankBall E C = fun j x y => decide (Within E (· ∈ C) x j y) :=
    funext (rank_ball E C)
  rw [rankBlock,t]; rfl

end
end SparseFO
