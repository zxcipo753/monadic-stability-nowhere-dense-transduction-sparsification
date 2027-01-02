module
public import SparseFO.RankedLayout

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {n r j : ℕ} {E : Fin n → Fin n → Prop} {S : Finset (Fin n)} {x y : Fin n}

def rankPath (E : Fin n → Fin n → Prop) (S : Finset (Fin n)) (r : ℕ)
    (x y : Fin n) : Finset (Fin n) :=
  if h : x ∈ S ∧ y ∈ S then
    let a := (rankNumbers S).symm ⟨x,h.1⟩
    let b := (rankNumbers S).symm ⟨y,h.2⟩
    let l := (((pathTable (rankLists E S) r).get a).get b).getD []
    l.toFinset.image (fun i => (rankNumbers S i).val)
  else ∅

theorem rank_path (h : Within E (· ∈ S) x r y) :
    let z := rankPath E S r x y
    z.card ≤ r+1 ∧ z ⊆ S ∧ Within E (· ∈ z) x r y := by
  obtain ⟨a,b,rfl,rfl,q⟩ := live_path h
  let e := rankNumbers S
  let i := e.symm a
  let j := e.symm b
  let f := fun i => (rankNumbers S i).val
  have eq (i j : Fin S.card) : rankEdge E S i j ↔ InducedEdge E S (e i) (e j) := Iff.rfl
  have t : ClosedBall (rankEdge E S) r i j :=
    (mapped_ball e eq r i j).mpr (by simpa [i,j] using q)
  have u := (path_row (rank_lists E S) r i j).mpr t
  obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp u
  have kl : ((pathTable (rankLists E S) r).get i).get j = some l := by
    rw [pathTable,vector_read]; exact hl
  obtain ⟨card,walk,_⟩ := shortest_support (rank_lists E S) i j r l kl
  have out : rankPath E S r a.val b.val = l.toFinset.image f := by
    rw [rankPath,dite_eq_left (And.intro a.property b.property)]
    change (Option.getD (((pathTable (rankLists E S) r).get i).get j) []).toFinset.image f = _
    rw [kl]; rfl
  dsimp only
  rw [out]
  refine ⟨card_image_le.trans card,?_,?_⟩
  · intro x m
    obtain ⟨v,_,rfl⟩ := mem_image.mp m
    exact (rankNumbers S v).property
  have p := project_walk (R := E) f (fun _ _ d => .inr d) walk
  have ea : f i = a.val := congrArg Subtype.val (e.apply_symm_apply a)
  have eb : f j = b.val := congrArg Subtype.val (e.apply_symm_apply b)
  rw [ea,eb] at p
  exact within_mono p (fun _ m => mem_image.mpr m)

def backPath (H : PrefixRun E (3*r) j S) (A : Layout E r S) (i : BlockId A) (k : Fin j) :=
  rankPath E (earlierSet H k) (3*r) (headVertex A i).val (H.past.c k)

theorem back_path (H : PrefixRun E (3*r) j S) (A : Layout E r S) (i : BlockId A) (k : Fin j) :
    let z := backPath H A i k
    z.card ≤ 3*r+1 ∧ (∀ x ∈ z, H.past.live k x) ∧
      Within E (· ∈ z) (headVertex A i).val (3*r) (H.past.c k) := by
  have near := H.back _ (headVertex A i).property k
  have w : Within E (· ∈ earlierSet H k) (headVertex A i).val (3*r) (H.past.c k) :=
    within_mono near (fun x t => mem_filter.mpr ⟨mem_univ _,t⟩)
  obtain ⟨u,v,t⟩ := rank_path w
  exact ⟨u,fun _ m => (mem_filter.mp (v m)).2,t⟩

def rankPaths (H : PrefixRun E (3*r) j S) (A : Layout E r S) (i : BlockId A) :
    PathChoice H (ClusterPiece A i) :=
  ⟨_,(head_vertex A i).1,(head_vertex A i).2,backPath H A i,
    fun k => (back_path H A i k).1,fun k => (back_path H A i k).2.1,
    fun k => (back_path H A i k).2.2⟩

end
end SparseFO
