module
public import SparseFO.HistoryTables

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {X : Type} {G : X → X → Prop} {l : List X} {B : List (List X)}
    {r j n : ℕ}

section
variable {E : X → X → Prop} {S : Finset X}

theorem block_head (h : BallBlocks G r l B) :
    ∀ a ∈ B, a ≠ [] ∧ ∀ v, a.head? = some v → ∀ z, Enlarged G r a z → ClosedBall G (3*r) v z := by
  induction h with
  | done => simp
  | step v a b B near _ _ ih =>
    intro u t
    rcases List.mem_cons.mp t with eq|m
    · subst u
      refine ⟨by simp,?_⟩
      intro x hx z hz
      obtain rfl : v = x := Option.some.inj hx
      obtain ⟨y,hy,d⟩ := hz
      rcases List.mem_cons.mp hy with eq|m
      · subst y
        exact within_longer d (by omega)
      exact path_plus (near y m) d (by omega)
    exact ih u m

def headVertex (A : Layout E r S) (i : BlockId A) :=
  (A.blocks.get i).head (block_head A.cut _ (List.get_mem _ i)).1

theorem head_vertex (A : Layout E r S) (i : BlockId A) :
    (headVertex A i).val ∈ ClusterPiece A i ∧ ∀ x ∈ ClusterPiece A i,
      Within E (· ∈ S) (headVertex A i).val (3*r) x := by
  obtain ⟨non,h⟩ := block_head A.cut _ (List.get_mem _ i)
  have v := h (headVertex A i) (List.head?_eq_some_head non)
  refine ⟨mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,headVertex A i,List.head_mem non,
    within_longer (r := 0) ⟨trivial,rfl⟩ (Nat.zero_le _)⟩),?_⟩
  intro z hz
  obtain ⟨u,m,rfl⟩ := mem_image.mp hz
  have t := project_walk (R := E) Subtype.val (fun _ _ e => Or.inr e) (v u (mem_filter.mp m).2)
  exact within_mono t (by rintro _ ⟨x,_,rfl⟩; exact x.property)

end

variable {E : Fin n → Fin n → Prop} {S : Finset (Fin n)}

def earlierSet (H : PrefixRun E (3*r) j S) (k : Fin j) :=
  univ.filter (H.past.live k)

def earlierPath (H : PrefixRun E (3*r) j S) (A : Layout E r S) (i : BlockId A) (k : Fin j) :=
  pathVertices E (earlierSet H k) (3*r) (headVertex A i).val (H.past.c k)

theorem earlier_path (H : PrefixRun E (3*r) j S) (A : Layout E r S) (i : BlockId A) (k : Fin j) :
    let z := earlierPath H A i k
    z.card ≤ 3*r+1 ∧ (∀ x ∈ z, H.past.live k x) ∧
      Within E (· ∈ z) (headVertex A i).val (3*r) (H.past.c k) := by
  have near := H.back _ (headVertex A i).property k
  have w : Within E (· ∈ earlierSet H k) (headVertex A i).val (3*r) (H.past.c k) :=
    within_mono near (fun x t => mem_filter.mpr ⟨mem_univ _,t⟩)
  obtain ⟨u,v,t⟩ := vertices_path w
  exact ⟨u,fun _ m => (mem_filter.mp (v m)).2,t⟩

def chosenPaths (H : PrefixRun E (3*r) j S) (A : Layout E r S) (i : BlockId A) :
    PathChoice H (ClusterPiece A i) :=
  ⟨_,(head_vertex A i).1,(head_vertex A i).2,earlierPath H A i,
    fun k => (earlier_path H A i k).1,fun k => (earlier_path H A i k).2.1,
    fun k => (earlier_path H A i k).2.2⟩

end
end SparseFO
