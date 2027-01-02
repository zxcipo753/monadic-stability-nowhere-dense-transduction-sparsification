module
public import SparseFO.Resampling

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {X Y I : Type} {D : StructureOn L X} {M : Set X}
  {K : Structures L} {x : I → X} {h i j : I} [∀ n, Countable (L n)]

theorem free_direction (models : ComponentTheory D) (el : ElementaryBase D M)
    (free : AllFree K D x) (oi : x i ∉ M) (oj : x j ∉ M) (ne : i ≠ j) :
    ¬ Algebraic D (insert (x j) M) (x i) ∨ ¬ Algebraic D (insert (x i) M) (x j) := by
  by_contra! bad
  let v : Bool → X := fun c => if c then x j else x i
  exact interalgebraicity (v := v) models el
    (by rintro (_|_); exact oi; exact oj)
    (by rintro (_|_); exact bad.1; exact bad.2) (free i j ne)

variable [Finite I]

theorem reduce_three (models : ComponentTheory D) (el : ElementaryBase D M)
    (free : AllFree K D x) (oh : x h ∉ M) (oi : x i ∉ M) (oj : x j ∉ M) (ne : i ≠ j)
    (hi : ApartAt D M (x h) (x i)) (hj : ApartAt D M (x h) (x j)) :
    ∃ (Y : Type) (E : StructureOn L Y) (y : I → Y) (N : Set Y), Enlargement D E ∧
      SameTuple D x E y ∧ ElementaryBase E N ∧ (∃ a b, a ≠ b ∧ SeparateAt E N (y a) (y b)) ∧
      {k | y k ∉ N} ⊂ {k | x k ∉ M} := by
  have aux {i j : I} (oj : x j ∉ M) (hi : ApartAt D M (x h) (x i))
      (hj : ApartAt D M (x h) (x j)) (f : ¬ Algebraic D (insert (x j) M) (x i)) :
      ∃ (Y : Type) (E : StructureOn L Y) (y : I → Y) (N : Set Y), Enlargement D E ∧
        SameTuple D x E y ∧ ElementaryBase E N ∧ (∃ a b, a ≠ b ∧ SeparateAt E N (y a) (y b)) ∧
        {k | y k ∉ N} ⊂ {k | x k ∉ M} := by
    obtain ⟨Y,E,y,N,step,same,elem,sep,kept⟩ :=
      reduce_positions ((models .self).2 _ el) oh hi hj f
    have diff : h ≠ i := by
      rintro rfl
      exact outside_dependent oh hi
    exact ⟨Y,E,y,N,step,same,elem,⟨h,i,diff,sep⟩,
      fun k g t => g (kept k (Or.inr t)),fun g => g oj (kept j (Or.inl rfl))⟩
  rcases free_direction models el free oi oj ne with f|f
  · exact aux oj hi hj f
  exact aux oi hj hi f

def TwoConfiguration (D : StructureOn L X) (x : I → X) (S : Finset I) :=
  ∃ (Y : Type) (E : StructureOn L Y) (y : I → Y) (N : Set Y), Enlargement D E ∧
    SameTuple D x E y ∧ ElementaryBase E N ∧ (∃ a b, a ≠ b ∧ SeparateAt E N (y a) (y b)) ∧
    ∀ k, k ∈ S ↔ y k ∉ N

theorem start_positions [Nontrivial I] (free : AllFree K D x) :
    ∃ S, TwoConfiguration D x S := by
  obtain ⟨i,j,ne⟩ := exists_pair_ne I
  let _ := Fintype.ofFinite I
  have hv : InBase (Set.range x) x := fun k => ⟨k,rfl⟩
  obtain ⟨u,f,N,_,keep,_,_,_,_,_,_,el,sep⟩ :=
    free_extension (Set.countable_range x) (hv i) (hv j) (free i j ne)
  let _ : Nonempty X := ⟨x i⟩
  exact ⟨univ.filter (fun k => f (x k) ∉ N),_,_,f ∘ x,N,.step .self u,
    fun P _ p => keep I P p x hv,el,⟨i,j,ne,sep⟩,by simp⟩

/-- Minimize the outside set directly. A third position is independent
of at least one of the two designated entries. On the other two positions
one direction must be nonalgebraic. Redrawing the blocks in that direction
strictly decreases the set even if the designated pair changes. -/
theorem two_positions [Nontrivial I] (models : ComponentTheory D) (free : AllFree K D x) :
    ∃ (Y : Type) (E : StructureOn L Y) (y : I → Y) (N : Set Y) (i j : I),
      Enlargement D E ∧ SameTuple D x E y ∧ ElementaryBase E N ∧ i ≠ j ∧
      SeparateAt E N (y i) (y j) ∧ ∀ k, k ≠ i → k ≠ j → y k ∈ N := by
  let _ := Fintype.ofFinite I
  let s := univ.filter (TwoConfiguration D x)
  obtain ⟨S,hS⟩ := start_positions free
  have ex : s.Nonempty := ⟨S,mem_filter.mpr ⟨mem_univ _,hS⟩⟩
  obtain ⟨B,bm,least⟩ := exists_min_image s card ex
  obtain ⟨Y,E,y,N,ext,same,el,⟨i,j,ne,sep⟩,whereB⟩ := (mem_filter.mp bm).2
  refine ⟨Y,E,y,N,i,j,ext,same,el,ne,sep,?_⟩
  intro k ki kj
  by_contra outside
  have law : ComponentTheory E := enlarge_law models ext
  have full := free_transport same free
  have u := (law .self).2 _ el
  have red : ∃ (Z : Type) (G : StructureOn L Z) (z : I → Z) (O : Set Z), Enlargement E G ∧
      SameTuple E y G z ∧ ElementaryBase G O ∧ (∃ a b, a ≠ b ∧ SeparateAt G O (z a) (z b)) ∧
      {l | z l ∉ O} ⊂ {l | y l ∉ N} := by
    rcases u.split (x := y i) (y := y j) sep.2.2 (y k) with g|g
    · exact reduce_three law el full sep.1 sep.2.1 outside kj.symm sep.2.2 g
    exact reduce_three law el full sep.2.1 sep.1 outside ki.symm (u.sym sep.2.2) g
  obtain ⟨Z,G,z,O,step,t,e,p,sub⟩ := red
  let C := univ.filter fun l => z l ∉ O
  have wc (l) : l ∈ C ↔ z l ∉ O := by simp [C]
  have small : C ⊂ B := by
    exact ⟨fun l h => (whereB l).mpr (sub.1 ((wc l).mp h)),fun g =>
      sub.2 (fun l h => (wc l).mp (g ((whereB l).mpr h)))⟩
  exact (not_lt_of_ge (least C (mem_filter.mpr ⟨mem_univ _,
    ⟨Z,G,z,O,enlarge_trans ext step,tuple_trans same t,e,p,wc⟩⟩))) (card_lt_card small)

end SparseFO
