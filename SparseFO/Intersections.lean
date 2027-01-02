module
public import SparseFO.Bridges

@[expose] public section
open scoped Classical
open Finset
namespace SparseFO

variable {U B N X : Type} {H : Facts U B N X} {M L P Q : Set X}
  {x y : X} {r : ℕ}

theorem piece_subset (p : Piece H M P) (q : Piece H L Q)
    (a : Meets P Q) (d : ¬ Meets P L) : P ⊆ Q := by
  obtain ⟨z,h,k⟩ := a
  exact fun _ hz => piece_induction p (R := fun x => x ∈ Q) h k
    (fun {_ _} _ hu hv e => q.closed hu e (fun m => d ⟨_,hv,m⟩)) hz

theorem piece_disjoint (p : Piece H M P) (q : Piece H M Q) (d : P ≠ Q) :
    ¬ Meets P Q := by
  rintro ⟨x,h,k⟩
  exact d (Set.Subset.antisymm
    (piece_subset p q ⟨x,h,k⟩ (fun ⟨_,a,b⟩ => p.away a b))
    (piece_subset q p ⟨x,k,h⟩ (fun ⟨_,a,b⟩ => q.away a b)))

theorem escape_copies (C : Copies H M) (i : ℕ) (hx : x ∈ C.part i) (hy : y ∉ C.part i)
    (F : Finset X) (n : ℕ) : ∃ l : Fin n → X, Function.Injective l ∧
      (∀ j, l j ∉ F) ∧ ∀ j, ∃ g, Auto H g ∧ g x = l j ∧ g y = y ∧
        (∀ z, z ∉ C.part i → z ∈ F → g z = z) ∧ (∀ Q, Piece H M Q → y ∈ Q → l j ∉ Q) := by
  obtain ⟨k,hk⟩ := tail_clear (insert y F) C.part C.apart
  let t := fun j : Fin n => k+i+1+j.val
  have aux (j : Fin n) : ∃ g, Auto H g ∧ g x ∈ C.part (t j) ∧ g y = y ∧
      ∀ z, z ∉ C.part i → z ∈ F → g z = z := by
    obtain ⟨g,a,_,_,f,_,fix⟩ := component_swap C (show i ≠ t j by unfold t; omega)
    exact ⟨g,a,f x hx,fix y hy (hk _ (by unfold t; omega) _ (mem_insert_self y F)),
      fun z hz m => fix z hz (hk _ (by unfold t; omega) _ (mem_insert.mpr (Or.inr m)))⟩
  choose g a h f using aux
  refine ⟨fun j => g j x,?_,?_,fun j => ⟨g j,a j,rfl,(f j).1,(f j).2,?_⟩⟩
  · intro j u e
    change g j x = g u x at e
    have d := C.apart (h j) (show g j x ∈ C.part (t u) from e.symm ▸ h u)
    unfold t at d
    exact Fin.ext (by omega)
  · intro j hj
    exact hk (t j) (by unfold t; omega) _ (mem_insert.mpr (Or.inr hj)) (h j)
  · intro Q q hq bad
    exact hk (t j) (by unfold t; omega) y (mem_insert_self y F)
      (piece_subset q (C.piece (t j)) ⟨_,bad,h j⟩ (fun ⟨_,a,b⟩ => q.away a b) hq)

def SparseHost (H : Facts U B N X) := ∀ r, ∃ n, ¬ CliqueMinor (VisibleEdge H) r n

/-- The two opposite components may be different copies in one stream. -/
theorem unique_contact (nd : SparseHost H) (C : Copies H M) (D A : Copies H L)
    (i j k : ℕ) (a : Boundary H M (C.part i) x) (b : Boundary H M (C.part i) y)
    (hx : x ∈ D.part j) (hy : y ∈ A.part k) : D.part j = A.part k := by
  by_contra ne
  have d := piece_disjoint (D.piece j) (A.piece k) ne
  obtain ⟨r,w⟩ := copies_bridges C i a b
  obtain ⟨n,ban⟩ := nd (r+1)
  obtain ⟨l,li,_,f⟩ := escape_copies D j hx (fun h => d ⟨_,h,hy⟩) ∅ n
  obtain ⟨t,ti,other,s⟩ := escape_copies A k hy (fun h => d ⟨_,hx,h⟩) (univ.image l) n
  apply ban
  apply bridges_minor l t li ti (fun u v e => other v (e ▸ mem_image_of_mem l (mem_univ u)))
  intro u v
  obtain ⟨g,ag,gx,gy,_,out⟩ := f u
  obtain ⟨h,ah,hy',_,fix,_⟩ := s v
  have first := move_bridges ag w
  rw [gx,gy] at first
  have second := move_bridges ah first
  rw [hy',fix _ (out _ (A.piece k) hy) (mem_image_of_mem l (mem_univ u))] at second
  exact second


def Touches (H : Facts U B N X) (M P Q : Set X) := ∃ x ∈ Q, Boundary H M P x

def Linked (H : Facts U B N X) (M L P Q : Set X) :=
  Meets P L ∧ Meets Q M ∧ Touches H M P Q

theorem copy_touches (C : Copies H M) (i j : ℕ) (h : Touches H M (C.part i) Q) :
    Touches H M (C.part j) Q := by
  obtain ⟨x,hx,e⟩ := h
  exact ⟨x,hx,(equal_boundary C i j x).mp e⟩

theorem first_contact (p : Piece H M P) (q : Piece H L Q) (hit : Meets P Q)
    (base : Meets Q M) : Touches H M P Q := by
  obtain ⟨z,h,k⟩ := hit
  obtain ⟨y,hy,my⟩ := base
  by_contra none
  apply p.away _ my
  refine piece_induction q (R := fun t => t ∈ P) k h ?_ hy
  intro u v _ hu hv e
  exact p.closed hu e (fun m => none ⟨v,hv,m,u,hu,e⟩)

theorem turn_contact (p : Piece H M P) (q : Piece H L Q) (a : Meets P L)
    (h : Touches H M P Q) : Touches H L Q P := by
  obtain ⟨x,hx,_,z,hz,e⟩ := h
  by_cases b : z ∈ L
  · exact ⟨z,hz,b,x,hx,visible_symm e⟩
  exact first_contact q p ⟨z,q.closed hx (visible_symm e) b,hz⟩ a

theorem link_flip (p : Piece H M P) (q : Piece H L Q) (h : Linked H M L P Q) :
    Linked H L M Q P := ⟨h.2.1,h.1,turn_contact p q h.1 h.2.2⟩

theorem links_match (nd : SparseHost H) (C : Copies H M) (D A : Copies H L)
    (a : Linked H M L (C.part 0) (D.part 0)) (b : Linked H M L (C.part 0) (A.part 0)) :
    D.part 0 = A.part 0 := by
  obtain ⟨x,hx,p⟩ := a.2.2
  obtain ⟨y,hy,q⟩ := b.2.2
  exact unique_contact nd C D A 0 0 0 p q hx hy

theorem transfer_link (C : Copies H M) (D : Copies H L)
    (a : Meets (C.part 0) L) (b : Meets (D.part 0) M)
    {i j : ℕ} (e : Touches H M (C.part i) (D.part j)) :
    Linked H M L (C.part 0) (D.part 0) := by
  have h := turn_contact (C.piece 0) (D.piece j) a (copy_touches C i 0 e)
  exact ⟨a,b,turn_contact (D.piece 0) (C.piece 0) b (copy_touches D j 0 h)⟩

theorem unlinked_equal (C : Copies H M) (D : Copies H L)
    (a : Meets (C.part 0) L) (b : Meets (D.part 0) M)
    (none : ¬ Linked H M L (C.part 0) (D.part 0)) {i j : ℕ}
    (hit : Meets (C.part i) (D.part j)) : C.part i = D.part j := by
  obtain ⟨z,h,k⟩ := hit
  apply Set.Subset.antisymm
  · apply piece_subset (C.piece i) (D.piece j) ⟨z,h,k⟩
    intro m
    have e := first_contact (D.piece j) (C.piece i) ⟨z,k,h⟩ m
    exact none (link_flip (D.piece 0) (C.piece 0) (transfer_link D C b a e))
  apply piece_subset (D.piece j) (C.piece i) ⟨z,k,h⟩
  intro m
  exact none (transfer_link C D a b (first_contact (C.piece i) (D.piece j) ⟨z,h,k⟩ m))

theorem unlinked_unique (C : Copies H M) (D : Copies H L)
    (a : Meets (C.part 0) L) (b : Meets (D.part 0) M)
    (none : ¬ Linked H M L (C.part 0) (D.part 0)) {i j k : ℕ}
    (u : Meets (C.part i) (D.part j)) (v : Meets (C.part i) (D.part k)) : j = k := by
  have eq := (unlinked_equal C D a b none u).symm.trans (unlinked_equal C D a b none v)
  exact D.apart (D.inside j) (eq ▸ D.inside j)

/-- For the other role A, its original point either belongs to the opposite
base or is in a different stream there. In either case it avoids D. -/
theorem linked_avoid (nd : SparseHost H) (C : Copies H M) (D : Copies H L)
    (A : Copies H M) (link : Linked H M L (C.part 0) (D.part 0))
    (other : ∀ i, C.part 0 ≠ A.part i) (anchor : ∀ j, A.pt 0 ∉ D.part j)
    (i j : ℕ) : ¬ Meets (A.part i) (D.part j) := by
  have hit := copy_touches D 0 j (link_flip (C.piece 0) (D.piece 0) link).2.2
  obtain ⟨x,hx,mx,y,hy,e⟩ := hit
  rintro ⟨z,h,k⟩
  by_cases m : Meets (D.part j) M
  · have edge := copy_touches A i 0 (first_contact (A.piece i) (D.piece j) ⟨z,h,k⟩ m)
    by_cases l : Meets (A.part 0) L
    · obtain ⟨u,hu,v⟩ := turn_contact (A.piece 0) (D.piece j) l edge
      exact other 0 (unique_contact nd D C A j 0 0 ⟨mx,y,hy,e⟩ v hx hu)
    obtain ⟨u,hu,_,v,hv,d⟩ := edge
    have hv' := (D.piece j).closed hu (visible_symm d) (fun f => l ⟨_,hv,f⟩)
    exact anchor j (piece_subset (A.piece 0) (D.piece j) ⟨v,hv,hv'⟩ l (A.inside 0))
  have cy := (C.piece 0).closed hx (visible_symm e) (fun f => m ⟨_,hy,f⟩)
  have sub := piece_subset (D.piece j) (C.piece 0) ⟨_,hy,cy⟩ m
  exact piece_disjoint (C.piece 0) (A.piece i) (other i) ⟨_,sub k,h⟩

end SparseFO
