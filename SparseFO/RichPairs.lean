module
public import SparseFO.DenseCore
public import SparseFO.Routes
public import Mathlib.Data.Fintype.Prod

@[expose] public section
open Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X I : Type} {E : X → X → Prop} {s u b : Finset X} {t : ℕ}

theorem distinct_choices [Nonempty X] (v : Finset I) (w : I → Finset X)
    (many : ∀ i ∈ v, v.card ≤ (w i).card) :
    ∃ f : I → X, (∀ i ∈ v, f i ∈ w i) ∧ Set.InjOn f v := by
  classical
  induction v using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary X,by simp,by simp⟩
  | @insert i v fresh ih =>
    rw [card_insert_of_notMem fresh] at many
    obtain ⟨f,good,inj⟩ := ih fun j hj =>
      le_trans (Nat.le_succ _) (many j (mem_insert_of_mem hj))
    obtain ⟨x,hx,no⟩ := exists_mem_notMem_of_card_lt_card
      (lt_of_le_of_lt (card_image_le (f := f)) (many i (mem_insert_self i v)))
    refine ⟨fun j => if j = i then x else f j,?_,?_⟩
    · intro j hj
      dsimp only
      split
      · rename_i eq
        exact eq.symm ▸ hx
      · rename_i ne
        exact good j ((mem_insert.mp hj).resolve_left ne)
    intro a ha c hc eq
    change a ∈ insert i v at ha
    change c ∈ insert i v at hc
    dsimp only at eq
    split at eq <;> split at eq
    · exact Eq.trans (by assumption : a = i) (Eq.symm (by assumption : c = i))
    · rename_i _ ne
      exact (no (mem_image.mpr ⟨c,(mem_insert.mp hc).resolve_left ne,eq.symm⟩)).elim
    · rename_i ne _
      exact (no (mem_image.mpr ⟨a,(mem_insert.mp ha).resolve_left ne,eq⟩)).elim
    rename_i na nc
    exact inj ((mem_insert.mp ha).resolve_left na) ((mem_insert.mp hc).resolve_left nc) eq

def SharedNeighbors (E : X → X → Prop) (b : Finset X) (x y : X) :=
  b.filter fun z => E z x ∧ E z y

theorem rich_routes (h : Simple E) (sub : u ⊆ s) (bs : b ⊆ s) (dis : Disjoint b u)
    (f : Fin t → X) (inj : Function.Injective f) (mem : ∀ i, f i ∈ u)
    (rich : ∀ i j, i < j → t*t ≤ (SharedNeighbors E b (f i) (f j)).card)
    [Nonempty X] : Nonempty (Routes E s t 2) := by
  let v := univ.filter fun p : Fin t × Fin t => p.1 < p.2
  let w := fun p : Fin t × Fin t => SharedNeighbors E b (f p.1) (f p.2)
  have sz : v.card ≤ t*t := by
    simpa using card_filter_le (univ : Finset (Fin t × Fin t)) (fun p => p.1 < p.2)
  obtain ⟨g,good,uniq⟩ := distinct_choices v w
    (fun p hp => sz.trans (rich _ _ (mem_filter.mp hp).2))
  have use (i j) (ij : i < j) : (i,j) ∈ v := mem_filter.mpr ⟨mem_univ _,ij⟩
  have ok (i j) (ij : i < j) : g (i,j) ∈ b ∧ E (g (i,j)) (f i) ∧ E (g (i,j)) (f j) :=
    mem_filter.mp (good _ (use i j ij))
  let p := fun i j (k : ℕ) => if k = 0 then f i else if k = 1 then g (i,j) else f j
  refine ⟨⟨f,p,by decide,inj,fun i => sub (mem i),fun _ _ _ => rfl,fun _ _ _ => rfl,?_,?_,?_,?_⟩⟩
  · intro i j ij k kh
    unfold p
    split
    · exact sub (mem i)
    split
    · exact bs (ok i j ij).1
    exact sub (mem j)
  · intro i j ij k kh
    rcases (by omega : k = 0 ∨ k = 1) with rfl|rfl
    · exact h.2 _ _ (ok i j ij).2.1
    exact (ok i j ij).2.2
  · intro i j ij k hk kh a
    rw [show k = 1 by omega]
    exact fun (eq : g (i,j) = f a) => disjoint_left.mp dis (ok i j ij).1 (eq.symm ▸ mem a)
  intro i j ij k hk kh a c ac l hl lh eq
  have e : g (i,j) = g (a,c) := by
    rw [show k = 1 by omega,show l = 1 by omega] at eq
    exact eq
  have same := uniq (use i j ij) (use a c ac) e
  exact ⟨congrArg Prod.fst same,congrArg Prod.snd same,by omega⟩

theorem find_poor (h : Simple E) (sub : u ⊆ s) (bs : b ⊆ s) (dis : Disjoint b u)
    (no : ¬ Nonempty (Routes E s t 2)) (z : X) (many : t ≤ (u.filter (E z)).card) :
    ∃ p : X × X, p.1 ∈ u ∧ p.2 ∈ u ∧ p.1 ≠ p.2 ∧ E z p.1 ∧ E z p.2 ∧
      (SharedNeighbors E b p.1 p.2).card < t*t := by
  let _ : Nonempty X := ⟨z⟩
  obtain ⟨v,vu,vc⟩ := le_card_iff_exists_subset_card.mp many
  let e := (equivFinOfCardEq vc).symm
  have pair (i) : (e i).val ∈ u ∧ E z (e i).val := mem_filter.mp (vu (e i).property)
  by_contra bad
  apply no
  refine rich_routes h sub bs dis (fun i => (e i).val) (fun _ _ eq => e.injective (Subtype.ext eq))
    (fun i => (pair i).1) ?_
  intro i j ij
  exact le_of_not_gt fun lt => bad ⟨((e i).val,(e j).val),(pair i).1,(pair j).1,
    fun eq => ij.ne (e.injective (Subtype.ext eq)),(pair i).2,(pair j).2,lt⟩

def PickedEdges (b : Finset X) (f : X → X × X) (x y : X) :=
  ∃ z ∈ b, f z = (x,y) ∨ f z = (y,x)

theorem pick_middle (h : Simple E) (sub : u ⊆ s) (bs : b ⊆ s) (dis : Disjoint b u)
    (f : X → X × X) (edge : ∀ z ∈ b, E z (f z).1 ∧ E z (f z).2) :
    Nonempty (Bisection E (PickedEdges b f) s u) := by
  let mid := fun x y => if h : PickedEdges b f x y then Classical.choose h else x
  have pick (x y) (a : PickedEdges b f x y) :
      mid x y ∈ b ∧ (f (mid x y) = (x,y) ∨ f (mid x y) = (y,x)) := by
    simp only [mid,dite_eq_left a]
    exact Classical.choose_spec a
  have adj (x y) (a : PickedEdges b f x y) : E (mid x y) x ∧ E (mid x y) y := by
    obtain ⟨mem,eq⟩ := pick x y a
    have v := edge _ mem
    rcases eq with eq|eq <;> rw [eq] at v
    · exact v
    exact v.symm
  refine ⟨⟨mid,sub,fun x y a => disjoint_left.mp dis (pick x y a).1,
    fun x y a => bs (pick x y a).1,fun x y a => h.2 _ _ (adj x y a).1,
    fun x y a => (adj x y a).2,?_⟩⟩
  intro x y z w a c eq
  have p := (pick x y a).2
  rw [eq] at p
  rcases p with p|p <;> rcases (pick z w c).2 with q|q <;>
    rw [p,Prod.mk.injEq] at q
  · exact Or.inl q
  · exact Or.inr q
  · exact Or.inr q.symm
  exact Or.inl q.symm

theorem poor_graph (h : Simple E) (sub : u ⊆ s) (bs : b ⊆ s) (dis : Disjoint b u)
    (no : ¬ Nonempty (Routes E s t 2)) (many : ∀ z ∈ b, t ≤ (u.filter (E z)).card) :
    ∃ J, Simple J ∧ Nonempty (Bisection E J s u) ∧ b.card ≤ IncCount J u u * (t*t) := by
  let P := fun z (p : X × X) => p.1 ∈ u ∧ p.2 ∈ u ∧ p.1 ≠ p.2 ∧ E z p.1 ∧ E z p.2 ∧
    (SharedNeighbors E b p.1 p.2).card < t*t
  have existsF (z) : ∃ p, z ∈ b → P z p := by
    by_cases m : z ∈ b
    · obtain ⟨p,hp⟩ := find_poor h sub bs dis no z (many z m)
      exact ⟨p,fun _ => hp⟩
    exact ⟨(z,z),fun a => (m a).elim⟩
  choose f hf using existsF
  let J := PickedEdges b f
  have symm : Simple J := by
    constructor
    · rintro x ⟨z,hz,e⟩
      have eq := or_self_iff.mp e
      have ne := (hf z hz).2.2.1
      rw [eq] at ne
      exact ne rfl
    rintro x y ⟨z,hz,e⟩
    exact ⟨z,hz,e.symm⟩
  refine ⟨J,symm,pick_middle h sub bs dis f (fun z m => ⟨(hf z m).2.2.2.1,(hf z m).2.2.2.2.1⟩),?_⟩
  let W := fun p : X × X => SharedNeighbors E b p.1 p.2
  have cover : b ⊆ (b.image f).biUnion W := by
    intro z hz
    exact mem_biUnion.mpr ⟨f z,mem_image_of_mem _ hz,
      mem_filter.mpr ⟨hz,(hf z hz).2.2.2.1,(hf z hz).2.2.2.2.1⟩⟩
  have small (p) (hp : p ∈ b.image f) : (W p).card ≤ t*t := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    exact (hf z hz).2.2.2.2.2.le
  have inc : (b.image f).card ≤ IncCount J u u := by
    rw [← incidence_product]
    apply card_le_card
    intro p hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(hf z hz).1,(hf z hz).2.1⟩,z,hz,Or.inl rfl⟩
  exact (card_le_card cover).trans ((card_biUnion_le_card_mul _ _ _ small).trans
    (Nat.mul_le_mul_right _ inc))

end
end SparseFO
