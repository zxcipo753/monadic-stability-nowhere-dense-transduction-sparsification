module
public import SparseFO.MappedBlocks
public import SparseFO.PathSupport

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {n r : ℕ} {E : Fin n → Fin n → Prop} {x y : Fin n}
    {S : Finset (Fin n)}

theorem live_path (h : Within E (· ∈ S) x r y) :
    ∃ a b : ↥S, a.val = x ∧ b.val = y ∧ ClosedBall (InducedEdge E S) r a b := by
  induction r generalizing y with
  | zero =>
    obtain ⟨m,rfl⟩ := h
    exact ⟨⟨_,m⟩,⟨_,m⟩,rfl,rfl,trivial,rfl⟩
  | succ r ih =>
    rcases h with t|⟨m,z,w,e⟩
    · obtain ⟨a,b,i,j,d⟩ := ih t
      exact ⟨a,b,i,j,.inl d⟩
    obtain ⟨a,b,i,j,d⟩ := ih w
    exact ⟨a,⟨_,m⟩,i,rfl,.inr ⟨trivial,b,d,by change E b.val y; rwa [j]⟩⟩

def pathVertices (E : Fin n → Fin n → Prop) (S : Finset (Fin n)) (r : ℕ)
    (x y : Fin n) : Finset (Fin n) :=
  if h : x ∈ S ∧ y ∈ S then
    let a := (localNumbers S).symm ⟨x,h.1⟩
    let b := (localNumbers S).symm ⟨y,h.2⟩
    let l := (((pathTable (localLists E S) r).get a).get b).getD []
    l.toFinset.image (fun i => (localNumbers S i).val)
  else ∅

theorem vertices_path (h : Within E (· ∈ S) x r y) :
    let z := pathVertices E S r x y
    z.card ≤ r+1 ∧ z ⊆ S ∧ Within E (· ∈ z) x r y := by
  obtain ⟨a,b,rfl,rfl,q⟩ := live_path h
  let e := localNumbers S
  let i := e.symm a
  let j := e.symm b
  let f := fun i => (localNumbers S i).val
  have eq (i j : Fin S.card) : localEdge E S i j ↔ InducedEdge E S (e i) (e j) := Iff.rfl
  have t : ClosedBall (localEdge E S) r i j :=
    (mapped_ball e eq r i j).mpr (by simpa [i,j] using q)
  have u := (path_row (local_lists E S) r i j).mpr t
  obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp u
  have kl : ((pathTable (localLists E S) r).get i).get j = some l := by
    rw [pathTable,vector_read]; exact hl
  obtain ⟨card,walk,_⟩ := shortest_support (local_lists E S) i j r l kl
  have out : pathVertices E S r a.val b.val = l.toFinset.image f := by
    rw [pathVertices,dite_eq_left (And.intro a.property b.property)]
    change (Option.getD (((pathTable (localLists E S) r).get i).get j) []).toFinset.image f = _
    rw [kl]; rfl
  dsimp only
  rw [out]
  refine ⟨card_image_le.trans card,?_,?_⟩
  · intro x m
    obtain ⟨v,_,rfl⟩ := mem_image.mp m
    exact (localNumbers S v).property
  have p := project_walk (R := E) f (fun _ _ d => .inr d) walk
  have ea : f i = a.val := congrArg Subtype.val (e.apply_symm_apply a)
  have eb : f j = b.val := congrArg Subtype.val (e.apply_symm_apply b)
  rw [ea,eb] at p
  exact within_mono p (fun _ m => mem_image.mpr m)

end
end SparseFO
