module
public import SparseFO.FullRank
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Basic.Finite.Sigma

@[expose] public section
open Filter
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {X I J V W : Type} {D : StructureOn L X} {M : Set X}

def InBase (M : Set X) (a : I → X) := ∀ i, a i ∈ M

/-- Ordinary FO definability with parameters in M. Each mark is a finite
set from M, so it abbreviates a finite disjunction of equalities. -/
def Over (D : StructureOn L X) (M : Set X) (R : (I → X) → Prop) :=
  ∃ (P : Type) (_ : Finite P) (f : RealFO L P I) (m : P → Finset X),
    (∀ p, ↑(m p) ⊆ M) ∧ ∀ a, RealSat D f m a ↔ R a

theorem over_pre {R : (I → X) → Prop} (h : Over D M R) (g : I → J) :
    Over D M (fun b => R (b ∘ g)) := by
  obtain ⟨P,_,f,m,hm,eq⟩ := h
  exact ⟨P,inferInstance,.subst id g f,m,hm,fun b => eq _⟩

theorem over_fix [Finite I] {R : (V → X) → Prop} (h : Over D M R) (g : V → I ⊕ J)
    {a : I → X} (ha : InBase M a) : Over D M (fun b => R (Sum.elim a b ∘ g)) := by
  obtain ⟨P,_,f,m,hm,eq⟩ := h
  refine ⟨I ⊕ P,inferInstance,NameInputs f g,Names a m,?_,fun b =>
    (names_correct _ _ _ _ _ _).trans (eq _)⟩
  rintro (i|p)
  · simpa [Names] using ha i
  exact hm p

theorem over_not {R : (I → X) → Prop} (h : Over D M R) : Over D M (fun a => ¬ R a) := by
  obtain ⟨P,_,f,m,hm,eq⟩ := h
  exact ⟨P,inferInstance,.neg f,m,hm,fun a => not_congr (eq a)⟩

theorem over_and {R S : (I → X) → Prop} (h : Over D M R) (g : Over D M S) :
    Over D M (fun a => R a ∧ S a) := by
  obtain ⟨P,_,f,m,hm,ef⟩ := h
  obtain ⟨Q,_,d,v,hv,ed⟩ := g
  exact ⟨P ⊕ Q,inferInstance,.conj (.subst Sum.inl id f) (.subst Sum.inr id d),Sum.elim m v,
    by rintro (p|q); exact hm p; exact hv q,fun a => and_congr (ef a) (ed a)⟩

theorem over_all [Finite J] {R : J → (I → X) → Prop} (h : ∀ j, Over D M (R j)) :
    Over D M (fun a => ∀ j, R j a) := by
  unfold Over at h
  choose P fP f m hm e using h
  let _ : ∀ j, Finite (P j) := fP
  refine ⟨Σ j, P j,inferInstance,.allOf fun j => .subst (Sigma.mk j) id (f j),
    fun p => m p.1 p.2,fun p => hm _ _,?_⟩
  exact fun a => forall_congr' fun j => e j a

theorem over_ex [Finite J] {R : (J ⊕ I → X) → Prop} (h : Over D M R) :
    Over D M (fun a => ∃ y, R (Sum.elim y a)) := by
  obtain ⟨P,_,f,m,hm,eq⟩ := h
  exact ⟨P,inferInstance,.ex f,m,hm,fun a => exists_congr fun y => eq _⟩

/-- The elementary submodel criterion in the ambient structure. -/
def ElementaryBase (D : StructureOn L X) (M : Set X) :=
  ∀ (I : Type) [Finite I] (R : (I → X) → Prop), Over D M R →
    (∃ a, R a) → ∃ a, InBase M a ∧ R a

def Traces (D : StructureOn L X) (M : Set X) (a : I → X) (U : Ultrafilter (I → X)) :=
  (∀ᶠ u in (U : Filter (I → X)), InBase M u) ∧
    ∀ R, Over D M R → (R a ↔ ∀ᶠ u in (U : Filter (I → X)), R u)

theorem traces_exist [Finite I] (el : ElementaryBase D M) (a : I → X) :
    ∃ U, Traces D M a U := by
  let S : Set (Set (I → X)) := {s | ∃ R, Over D M R ∧ R a ∧
    ∀ x, InBase M x → R x → x ∈ s}
  have basic : Over D M (fun _ : I → X => True) := by
    exact ⟨Empty,inferInstance,.allOf (I := Empty) Empty.elim,Empty.elim,fun p => p.elim,
      fun _ => iff_of_true (fun i => i.elim) trivial⟩
  have finite (T : Finset (Set (I → X))) (h : ↑T ⊆ S) : (⋂₀ (T : Set (Set (I → X)))).Nonempty := by
    have each : ∀ i : ↥T, ∃ R, Over D M R ∧ R a ∧ ∀ x, InBase M x → R x → x ∈ i.val :=
      fun i => h i.property
    choose R hr ha sub using each
    obtain ⟨b,hb,hR⟩ := el _ _ (over_all hr) ⟨a,ha⟩
    exact ⟨b,Set.mem_sInter.mpr fun t ht => sub ⟨t,ht⟩ b hb (hR _)⟩
  obtain ⟨U,hU⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty S finite
  have pos (R) (hR : Over D M R) (ha : R a) : ∀ᶠ x in (U : Filter (I → X)), R x :=
    hU (show {x | R x} ∈ S from ⟨R,hR,ha,fun _ _ g => g⟩)
  refine ⟨U,hU (show {x | InBase M x} ∈ S from
    ⟨_,basic,trivial,fun _ p _ => p⟩),fun R hr => ⟨pos R hr,?_⟩⟩
  intro h
  by_contra no
  exact Ultrafilter.eventually_not.mp (pos _ (over_not hr) no) h

def BinaryOver (D : StructureOn L X) (M : Set X) (R : (I → X) → (J → X) → Prop) :=
  Over D M (fun u : I ⊕ J → X => R (u ∘ Sum.inl) (u ∘ Sum.inr))

def ProductType (D : StructureOn L X) (M : Set X) (a : I → X) (b : J → X)
    (P : Ultrafilter (I → X)) (Q : Ultrafilter (J → X)) :=
  ∀ R, BinaryOver D M R →
    (R a b ↔ ∀ᶠ x in (P : Filter (I → X)), ∀ᶠ y in (Q : Filter (J → X)), R x y)

def IndependentOver (D : StructureOn L X) (M : Set X) (a : I → X) (b : J → X) :=
  ∃ P Q, Traces D M a P ∧ Traces D M b Q ∧ ProductType D M a b P Q

theorem real_low [Finite I] [Finite J] {K : Structures L}
    (low : SingletonBounds K) (mem : K X D)
    {R : (I → X) → (J → X) → Prop} (over : BinaryOver D M R) : ∃ n, ¬ Ladder R n := by
  classical
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite J
  let e := Fintype.equivFin I
  let d := Fintype.equivFin J
  obtain ⟨P,_,f,m,_,eq⟩ := over
  let g := fun v : I ⊕ J => (Sum.inr (Sum.map e d v) :
    Empty ⊕ (Fin (Fintype.card I) ⊕ Fin (Fintype.card J)))
  obtain ⟨n,ban⟩ := tuple_bound_all low (RealFO.subst id g f)
  refine ⟨n,?_⟩
  rintro ⟨a,b,h⟩
  apply ban X D mem m Empty.elim
  refine ⟨fun i => a i ∘ e.symm,fun j => b j ∘ d.symm,fun i j => ?_⟩
  have comp : Sum.elim (Empty.elim : Empty → X) (Sum.elim (a i ∘ e.symm) (b j ∘ d.symm)) ∘ g =
      Sum.elim (a i) (b j) := by
    funext v
    cases v <;> simp [g]
  unfold ParamTest
  rw [RealSat,comp]
  exact (eq _).trans (h i j)

end SparseFO
