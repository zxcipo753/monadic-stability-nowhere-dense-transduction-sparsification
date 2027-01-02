module
public import SparseFO.MarkRecursion

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {n r Q l k : ℕ} {S C T : Finset (Fin n)} {E : Fin n → Fin n → Prop}

def owners (A : Layout E r S) (x : Fin n) :=
  univ.filter fun j : BlockId A => ∃ y ∈ A.blocks.get j, y.val = x

theorem has_owner (A : Layout E r S) {x : Fin n} (m : x ∈ S) : (owners A x).Nonempty := by
  let _ : DecidableEq (↥S) := Classical.typeDecidableEq _
  let y : ↥S := ⟨x,m⟩
  have a : y ∈ A.line := (List.mem_toFinset (a := y)).mp ((congrArg (fun s => y ∈ s)
    (greedy_list A.order).2).mpr (mem_univ _))
  rw [← blocks_partition A.cut] at a
  obtain ⟨b,u,t⟩ := List.mem_flatten.mp a
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp u
  exact ⟨j,mem_filter.mpr ⟨mem_univ _,y,t,rfl⟩⟩

def blockOwner (A : Layout E r S) (m : S.Nonempty) (x : Fin n) : BlockId A :=
  if h : x ∈ S then (owners A x).min' (has_owner A h)
  else (owners A (S.min' m)).min' (has_owner A (S.min'_mem m))

theorem owner_covers (A : Layout E r S) (m : S.Nonempty) (x : Fin n) (mx : x ∈ S)
    (z : Fin n) (q : Within E (· ∈ S) x r z) : z ∈ ClusterPiece A (blockOwner A m x) := by
  have t : blockOwner A m x ∈ owners A x := by
    rw [blockOwner,dite_eq_left mx]
    exact min'_mem _ _
  obtain ⟨u,a,e⟩ := (mem_filter.mp t).2
  let y : ↥S := ⟨z,within_end q⟩
  let _ : DecidableEq (Fin n) := Classical.typeDecidableEq _
  exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,u,a,inside_path u y (show Within E (· ∈ S) u.val r z by rw [e]; exact q)⟩,rfl⟩

def padSorted (C : Finset (Fin n)) (m : C.Nonempty) (j : Fin k) : Fin n :=
  if h : j.val < C.card then (C.orderIsoOfFin rfl ⟨j.val,h⟩).val else C.min' m

theorem sorted_mem (m : C.Nonempty) (j : Fin k) : padSorted C m j ∈ C := by
  rw [padSorted]
  split
  · exact Subtype.property _
  exact min'_mem _ _

theorem sorted_image (m : C.Nonempty) (b : C.card ≤ k) :
    univ.image (padSorted C m (k := k)) = C := by
  ext y
  constructor
  · intro h; obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact sorted_mem _ _
  intro h
  let v := (C.orderIsoOfFin rfl).symm ⟨y,h⟩
  refine mem_image.mpr ⟨Fin.castLE b v,mem_univ _,?_⟩
  rw [padSorted,dite_eq_left (show (Fin.castLE b v).val < C.card from v.isLt)]
  exact congrArg Subtype.val ((C.orderIsoOfFin rfl).apply_symm_apply ⟨y,h⟩)

def sortedNames {H : PrefixRun E (3*Radius Q) l S} (p : PathChoice H C) :
    CutNames C (NextSet p) (dropSlots Q l) :=
  let m : (C ∩ Cleared p).Nonempty := ⟨p.center,mem_inter.mpr ⟨p.mem,(drop_members p p.center).1⟩⟩
  ⟨padSorted _ m, fun j => (mem_inter.mp (sorted_mem m j)).1, fun x => by
    rw [sorted_image m ((card_le_card inter_subset_right).trans (cleared_bound p)),
      (drop_members p x).2,mem_inter]; tauto⟩

def firstGone (d : CutNames C T k) (x : Fin n) : Option (Fin k) :=
  let v := univ.filter fun i => d.point i = x
  if h : v.Nonempty then some (v.min' h) else none

theorem first_gone (d : CutNames C T k) {x : Fin n} (m : x ∈ C) :
    ((firstGone d x).isNone = true → x ∈ T) ∧ (firstGone d x).elim x d.point = x := by
  dsimp only [firstGone]
  split
  next t => exact ⟨by simp,(mem_filter.mp (min'_mem _ t)).2⟩
  next t =>
    refine ⟨fun _ => (d.residual x).mpr ⟨m,?_⟩,rfl⟩
    intro e
    obtain ⟨z,g,u⟩ := mem_image.mp e
    exact t ⟨z,mem_filter.mpr ⟨g,u⟩⟩

end
end SparseFO
