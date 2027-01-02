module
public import SparseFO.Support

@[expose] public section
open Filter Finset
open scoped Classical
namespace SparseFO

variable {W X : Type} {Lang : ℕ → Type} {K : Structures Lang}
  {D : StructureOn Lang W} {M : Set W} {V : Set X} {x : X}

noncomputable def External {n : ℕ} (M : Set W) (u : Fin n → W) :=
  univ.filter fun i => u i ∉ M

def MinimalArgs (a : DefinitionAt D M V x) :=
  ∀ z, a.value z = x → (External M a.args).card ≤ (External M z).card

theorem minimize_args (a : DefinitionAt D M V x) :
    ∃ z, a.value z = x ∧ ∀ t, a.value t = x → (External M z).card ≤ (External M t).card := by
  classical
  have some : ∃ k, ∃ z, a.value z = x ∧ (External M z).card = k :=
    ⟨_,_,a.gives,rfl⟩
  obtain ⟨z,h,e⟩ := Nat.find_spec some
  exact ⟨z,h,fun t ht => e.symm ▸ Nat.find_min' some ⟨t,ht,rfl⟩⟩

/-- Every component used by a shortest outside parameter list is needed in
every competing definition. Resample one entire component at a time. -/
theorem essential_component (low : SingletonBounds K) (mem : K W D) (el : ElementaryBase D M)
    (a b : DefinitionAt D M V x) (minimal : MinimalArgs a)
    (compare : BinaryOver D M fun z t => a.value z = b.value t)
    (i : Fin a.n) (out : a.args i ∉ M) :
    ∃ j, b.args j ∉ M ∧ SameComponent D M (a.args i) (b.args j) := by
  classical
  by_contra! no
  let v := Sum.elim a.args b.args
  let s := ComponentBlock D M v (.inl i)
  have inc : Sum.inl i ∈ s :=
    mem_filter.mpr ⟨mem_univ _,outside_dependent out⟩
  have miss (j : Fin b.n) : Sum.inr j ∉ s := by
    intro h
    have dep : SameComponent D M (a.args i) (b.args j) := (mem_filter.mp h).2
    by_cases g : b.args j ∈ M
    · exact dep (independent_symm low mem (base_independent el (fun _ => g) _))
    exact no j g dep
  obtain ⟨p,hp⟩ := traces_exist el (OnBlock v s)
  have sampled := (integrate_block low mem el v s (component_closed low mem el v _) p hp
    compare).mp (a.gives.trans b.gives.symm)
  obtain ⟨z,hz,e⟩ := (hp.1.and sampled).exists
  let r := Replace (SelectBlock s) v z
  have inBase (j) (h : j ∈ s) : r j ∈ M := by
    simpa [r,Replace,SelectBlock,h] using hz ⟨j,h⟩
  have fixed (j) (h : j ∉ s) : r j = v j := by simp [r,Replace,SelectBlock,h]
  have right : r ∘ Sum.inr = b.args := funext fun j => fixed _ (miss j)
  change a.value (r ∘ Sum.inl) = b.value (r ∘ Sum.inr) at e
  rw [right,b.gives] at e
  apply (minimal _ e).not_gt
  apply card_lt_card
  constructor
  · intro j hj
    have hj' : r (.inl j) ∉ M := (mem_filter.mp hj).2
    have eq := fixed _ (show Sum.inl j ∉ s from fun h => hj' (inBase _ h))
    exact mem_filter.mpr ⟨mem_univ _,fun m => hj' (eq.symm ▸ (m : v (.inl j) ∈ M))⟩
  · intro sub
    have h := sub (show i ∈ External M a.args from mem_filter.mpr ⟨mem_univ _,out⟩)
    exact (mem_filter.mp h).2 (inBase _ inc)

/-- Any set of positions intersecting all t-subsets has size at least
k - t + 1. Hence two such sets intersect when k ≥ 2t - 1. -/
theorem unavoidable_overlap {k t : ℕ} (big : 2*t ≤ k+1) (p q : Fin k → Prop)
    (a : ∀ s : Finset (Fin k), s.card = t → ∃ j ∈ s, p j)
    (b : ∀ s : Finset (Fin k), s.card = t → ∃ j ∈ s, q j) :
    ∃ j, p j ∧ q j := by
  classical
  have size (r : Fin k → Prop) (h : ∀ s : Finset (Fin k), s.card = t → ∃ j ∈ s, r j) :
      (univ.filter fun i => ¬ r i).card < t := by
    by_contra! bad
    obtain ⟨s,sub,card⟩ := exists_subset_card_eq bad
    obtain ⟨j,hj,g⟩ := h s card
    exact (mem_filter.mp (sub hj)).2 g
  by_contra! dis
  have sub : (univ.filter p) ⊆ univ.filter (fun j => ¬ q j) :=
    fun j hj => mem_filter.mpr ⟨mem_univ _,dis j (mem_filter.mp hj).2⟩
  have c := card_filter_add_card_filter_not (s := univ) p
  rw [card_univ,Fintype.card_fin] at c
  have := size p a
  have := size q b
  have := card_le_card sub
  omega

/-- The list rule after substituting the definitions of the earlier entries
in the maps recovering the point from each t-set of positions. -/
theorem list_support (low : SingletonBounds K) (mem : K W D) (el : ElementaryBase D M)
    (hx : x ∉ V) {k t : ℕ} (big : 2*t ≤ k+1) (labels : Fin k → W)
    (a : DefinitionAt D M V x)
    (sublist : ∀ s : Finset (Fin k), s.card = t → ∃ b : DefinitionAt D M V x,
      (BinaryOver D M fun z w => a.value z = b.value w) ∧
      ∀ j, b.args j ∉ M → ∃ i ∈ s, labels i ∉ M ∧ SameComponent D M (b.args j) (labels i)) :
    ∃ z, a.value z = x ∧ ∃ u, u ∉ M ∧ ∀ j, z j ∉ M → SameComponent D M u (z j) := by
  obtain ⟨z,hz,minimal⟩ := minimize_args a
  let d : DefinitionAt D M V x := {a with args := z, gives := hz}
  have one : ∃ i, z i ∉ M := by
    by_contra! none
    exact hx (hz ▸ a.base _ none)
  obtain ⟨i,hi⟩ := one
  let p := fun j r => labels r ∉ M ∧ SameComponent D M (z j) (labels r)
  have rel := dependence_equivalence low mem el
  have covers (j) (hj : z j ∉ M) (s : Finset (Fin k)) (hs : s.card = t) :
      ∃ r ∈ s, p j r := by
    obtain ⟨b,c,e⟩ := sublist s hs
    obtain ⟨l,hl,dep⟩ := essential_component low mem el d b minimal c j hj
    obtain ⟨r,hr,nr,dr⟩ := e l hl
    exact ⟨r,hr,nr,rel.trans (show Depends D M ⟨_,hj⟩ ⟨_,hl⟩ from dep)
      (show Depends D M ⟨_,hl⟩ ⟨_,nr⟩ from dr)⟩
  refine ⟨z,hz,z i,hi,fun j hj => ?_⟩
  obtain ⟨r,⟨nr,h⟩,_,g⟩ := unavoidable_overlap big (p i) (p j) (covers i hi) (covers j hj)
  exact rel.trans (show Depends D M ⟨_,hi⟩ ⟨_,nr⟩ from h)
    (rel.symm (show Depends D M ⟨_,hj⟩ ⟨_,nr⟩ from g))

end SparseFO
