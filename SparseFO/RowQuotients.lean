module
public import SparseFO.Role
import all SparseFO.Role
public import SparseFO.Support

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {I : Type} {X : I → Type} [DecidableEq I] {R : Matrix X} {i : I}

abbrev RowSort (R : Matrix X) (i : I) := ↥(Set.range (ObjectRow R i))
def ClassOfRow (R : Matrix X) (i : I) (x : X i) : RowSort R i := ⟨_,x,rfl⟩
def LiftRow (R : Matrix X) (i : I) (u : RowSort R i) : X i := Classical.choose u.property

theorem recover_row (u : RowSort R i) : ClassOfRow R i (LiftRow R i u) = u :=
  Subtype.ext (Classical.choose_spec u.property)

theorem map_update {Y : I → Type} (f : ∀ i, X i → Y i) (x : ∀ i, X i) (i : I) (v : X i) :
    (fun j => f j (update x i v j)) = update (fun j => f j (x j)) i (f i v) := by
  funext j
  by_cases e : j = i
  · subst j; simp
  rw [update_of_ne e,update_of_ne e]

theorem change_equal_rows (s : Finset I) (x y : ∀ i, X i)
    (eq : ∀ i ∈ s, ClassOfRow R i (x i) = ClassOfRow R i (y i))
    (out : ∀ i ∉ s, x i = y i) : R x = R y := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have e : x = y := funext fun i => out i (by simp)
    rw [e]
  | @insert i s hi ih =>
    have same : ObjectRow R i (x i) = ObjectRow R i (y i) :=
      congrArg Subtype.val (eq i (mem_insert_self _ _))
    have first := congrFun same x
    simp only [ObjectRow,update_eq_self] at first
    refine first.trans (ih (update x i (y i)) ?_ ?_)
    · intro j hj
      rw [update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
      exact eq j (mem_insert_of_mem hj)
    intro j hj
    by_cases e : j = i
    · subst j; simp
    rw [update_of_ne e]
    exact out j (by simp [e,hj])

def ReducedMatrix (R : Matrix X) : Matrix (RowSort R) :=
  fun u => R (fun i => LiftRow R i (u i))

theorem recover_matrix [Finite I] (R : Matrix X) (x : ∀ i, X i) :
    ReducedMatrix R (fun i => ClassOfRow R i (x i)) = R x := by
  let _ := Fintype.ofFinite I
  exact change_equal_rows univ _ _ (fun _ _ => recover_row _) (by simp)

theorem quotient_separates [Finite I] (R : Matrix X) (i : I) :
    Injective (ObjectRow (ReducedMatrix R) i) := by
  intro a b eq
  have atTest (x : ∀ j, X j) (u : RowSort R i) :
      ObjectRow (ReducedMatrix R) i u (fun j => ClassOfRow R j (x j)) = u.val x := by
    have hit : ObjectRow R i (LiftRow R i u) = u.val := Classical.choose_spec u.property
    have same := recover_matrix R (update x i (LiftRow R i u))
    rw [map_update (ClassOfRow R),recover_row] at same
    exact same.trans (congrFun hit x)
  apply Subtype.ext
  funext x
  rw [← atTest x a,← atTest x b,eq]

theorem quotient_tree (R : Matrix X) (i : I) (d : ℕ) {S : RowSort R i → Prop}
    (t : Tree (ObjectRow (ReducedMatrix R) i) d S) :
    Tree (ObjectRow R i) d (fun x => S (ClassOfRow R i x)) := by
  induction d generalizing S with
  | zero =>
    obtain ⟨u,hu⟩ := t
    exact ⟨LiftRow R i u,by dsimp only; rw [recover_row]; exact hu⟩
  | succ d ih =>
    obtain ⟨v,l,r⟩ := t
    let test := fun j => LiftRow R j (v j)
    have read (x : X i) :
        ObjectRow (ReducedMatrix R) i (ClassOfRow R i x) v = ObjectRow R i x test := by
      have same : ObjectRow R i (LiftRow R i (ClassOfRow R i x)) = ObjectRow R i x :=
        Classical.choose_spec (ClassOfRow R i x).property
      unfold ObjectRow ReducedMatrix
      rw [map_update (LiftRow R)]
      exact congrFun same test
    exact ⟨test,tree_mono (ih l) (fun x e => ⟨e.1,(read x) ▸ e.2⟩),
      tree_mono (ih r) (fun x e => ⟨e.1,fun g => e.2 ((read x).symm ▸ g)⟩)⟩

theorem quotient_rank (R : Matrix X) (i : I) (d : ℕ)
    (low : ¬ Tree (ObjectRow R i) (d+1) (fun _ => True)) :
    ¬ Tree (ObjectRow (ReducedMatrix R) i) (d+1) (fun _ => True) :=
  fun t => low (quotient_tree R i _ t)

theorem functional_link {A B : Type} (f : A → B) :
    ¬ RectangleOf (fun x y => f x = y) 2 := by
  rintro ⟨a,b,_,inj,hit⟩
  exact (show (0 : Fin 2) ≠ 1 by decide) (inj ((hit 0 0).symm.trans (hit 0 1)))

theorem row_link (R : Matrix X) (i : I) :
    Surjective (ClassOfRow R i) ∧ ¬ RectangleOf (fun x y => ClassOfRow R i x = y) 2 :=
  ⟨fun y => ⟨LiftRow R i y,recover_row y⟩,functional_link _⟩

theorem zero_rank_sort (R : Matrix X) (i : I)
    (low : ¬ Tree (ObjectRow R i) 1 (fun _ => True)) : Subsingleton (RowSort R i) := by
  constructor
  rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩
  apply Subtype.ext
  funext x
  exact propext ⟨fun h => by
    by_contra bad
    exact low ⟨x,⟨a,trivial,h⟩,b,trivial,bad⟩,fun h => by
    by_contra bad
    exact low ⟨x,⟨b,trivial,h⟩,a,trivial,bad⟩⟩

def OmitRow (R : Matrix X) (i : I) :
    Matrix (fun j : {j : I // j ≠ i} => RowSort R j) :=
  fun v => ∃ u, ReducedMatrix R u ∧ ∀ j : {j : I // j ≠ i}, u j = v j

theorem drop_zero_rank [Finite I] (R : Matrix X) (i : I)
    (low : ¬ Tree (ObjectRow R i) 1 (fun _ => True)) (x : ∀ j, X j) :
    OmitRow R i (fun j => ClassOfRow R j (x j)) ↔ R x := by
  rw [← recover_matrix R x]
  constructor
  · rintro ⟨u,g,e⟩
    have same : u = (fun j => ClassOfRow R j (x j)) := by
      funext j
      by_cases eq : j = i
      · subst j
        exact (zero_rank_sort R i low).elim _ _
      exact e ⟨j,eq⟩
    exact same ▸ g
  exact fun g => ⟨_,g,fun _ => rfl⟩

end
end SparseFO
