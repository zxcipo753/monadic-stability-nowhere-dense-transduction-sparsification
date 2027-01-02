module
public import SparseFO.NeighborhoodCover

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

def InducedEdge {X : Type} (G : X → X → Prop) (S : Finset X) (x y : ↥S) := G x.val y.val

structure Layout {X : Type} (G : X → X → Prop) (r : ℕ) (S : Finset X) where
  line : List ↥S
  blocks : List (List ↥S)
  order : GreedyList (ClosedBall (InducedEdge G S) r) univ (fun _ => 1) line
  cut : BallBlocks (InducedEdge G S) r line blocks

variable {X : Type} {G : X → X → Prop} {S : Finset X} {r : ℕ}

theorem layout_exists (G : X → X → Prop) (r : ℕ) (S : Finset X) : Nonempty (Layout G r S) := by
  obtain ⟨l,g⟩ := greedy_exists (ClosedBall (InducedEdge G S) r) univ (fun _ => 1)
  obtain ⟨B,b⟩ := blocks_exist (InducedEdge G S) r l
  exact ⟨l,B,g,b⟩

abbrev BlockId (A : Layout G r S) := Fin A.blocks.length

def ClusterPiece (A : Layout G r S) (i : BlockId A) :=
  (univ.filter (Enlarged (InducedEdge G S) r (A.blocks.get i))).image (Subtype.val : ↥S → X)

theorem piece_sub (A : Layout G r S) (i : BlockId A) : ClusterPiece A i ⊆ S := by
  intro x m
  obtain ⟨v,_,rfl⟩ := mem_image.mp m
  exact v.property

theorem piece_center (A : Layout G r S) (i : BlockId A) :
    ∃ v ∈ ClusterPiece A i, ∀ z ∈ ClusterPiece A i, Within G (· ∈ S) v (3*r) z := by
  obtain ⟨v,h,c⟩ := block_radius A.cut _ (List.get_mem _ i)
  have a : ClosedBall (InducedEdge G S) r v v :=
    within_longer (r := 0) ⟨trivial,rfl⟩ (Nat.zero_le _)
  refine ⟨v.val,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,v,h,a⟩),?_⟩
  intro z hz
  obtain ⟨u,m,rfl⟩ := mem_image.mp hz
  have t := project_walk (R := G) Subtype.val (fun _ _ e => Or.inr e) (c u (mem_filter.mp m).2)
  exact within_mono t (by rintro _ ⟨x,_,rfl⟩; exact x.property)

theorem load_sum {Y : Type} (E : Y → Y → Prop) (r : ℕ) (B : List (List Y)) (v : Y) :
    (∑ i : Fin B.length, if Enlarged E r (B.get i) v then 1 else 0) = BlockLoadAt E r B v := by
  induction B with
  | nil => simp [BlockLoadAt]
  | cons a B ih =>
    change (∑ i : Fin (B.length+1), if Enlarged E r ((a :: B).get i) v then 1 else 0) = _
    rw [Fin.sum_univ_succ]
    have eq (i : Fin B.length) : (a :: B).get i.succ = B.get i := rfl
    simp only [eq,List.get_cons_zero,ih]
    by_cases h : Enlarged E r a v <;> simp [BlockLoadAt,h,add_comm]

theorem piece_sum (A : Layout G r S) :
    (∑ i : BlockId A, (ClusterPiece A i).card) =
      ∑ z : ↥S, BlockLoadAt (InducedEdge G S) r A.blocks z := by
  simp only [ClusterPiece,card_image_of_injective _ (Subtype.val_injective)]
  simp_rw [← load_sum]
  rw [sum_comm (s := (univ : Finset ↥S))]
  exact sum_congr rfl fun i _ => by rw [sum_boole,Nat.cast_id]

end
end SparseFO
