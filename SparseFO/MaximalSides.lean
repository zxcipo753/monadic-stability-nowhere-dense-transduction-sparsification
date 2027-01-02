module
public import SparseFO.DirectionalFS
public import Mathlib.Order.Zorn
public import Mathlib.Data.Set.Finite.Lattice

@[expose] public section
open Function Set
open scoped Classical
namespace SparseFO
variable {L : ℕ → Type} {X I J : Type} {D : StructureOn L X} {M A B : Set X} {x : X}

def SetFS (D : StructureOn L X) (M B A : Set X) :=
  ∀ (I J : Type) [Finite I] [Finite J] (b : I → X) (a : J → X),
    InBase B b → InBase A a → FinSatOver D M b a

structure MaxSides (D : StructureOn L X) (M B A : Set X) : Prop where
  fs : SetFS D M B A
  outer : ∀ x, SetFS D M (insert x B) A → x ∈ B
  inner : ∀ x, SetFS D M B (insert x A) → x ∈ A

def SideOf (T : Set (Bool × X)) (i : Bool) : Set X := {x | (i,x) ∈ T}

theorem maximal_sides (h : SetFS D M B A) :
    ∃ B' A', B ⊆ B' ∧ A ⊆ A' ∧ MaxSides D M B' A' := by
  let S := {T : Set (Bool × X) | SetFS D M (SideOf T false) (SideOf T true)}
  let T : Set (Bool × X) := {z | if z.1 then z.2 ∈ A else z.2 ∈ B}
  have chain (c : Set (Set (Bool × X))) (hc : c ⊆ S) (linear : IsChain (· ⊆ ·) c)
      (ne : c.Nonempty) : ∃ u ∈ S, ∀ t ∈ c, t ⊆ u := by
    refine ⟨⋃₀ c,?_,fun _ ht => subset_sUnion_of_mem ht⟩
    intro I J _ _ b a hb ha
    let t := range (fun i => (false,b i)) ∪ range (fun j => (true,a j))
    have sub : t ⊆ ⋃₀ c := by
      rintro _ (⟨i,rfl⟩|⟨j,rfl⟩)
      · exact hb i
      exact ha j
    obtain ⟨u,hu,g⟩ := DirectedOn.exists_mem_subset_of_finite_of_subset_sUnion ne linear.directedOn
      ((finite_range _).union (finite_range _)) sub
    exact (show SetFS D M (SideOf u false) (SideOf u true) from hc hu) I J b a
      (fun i => g (Or.inl ⟨i,rfl⟩)) (fun j => g (Or.inr ⟨j,rfl⟩))
  obtain ⟨u,tu,hu,m⟩ := zorn_subset_nonempty S chain T h
  refine ⟨SideOf u false,SideOf u true,fun y hy => tu (a := (false,y)) hy,
    fun y hy => tu (a := (true,y)) hy,hu,?_,?_⟩
  · intro y e
    have yes : insert (false,y) u ∈ S := by
      change SetFS D M (SideOf _ _) (SideOf _ _)
      simpa [SideOf] using! e
    exact m yes (subset_insert _ _) (mem_insert _ _)
  intro y e
  have yes : insert (true,y) u ∈ S := by
    change SetFS D M (SideOf _ _) (SideOf _ _)
    simpa [SideOf] using! e
  exact m yes (subset_insert _ _) (mem_insert _ _)

theorem inserted_tuple {b : I → X} (h : InBase (insert x B) b) :
    ∃ (u : {i // b i ∈ B} → X) (f : I → Unit ⊕ {i // b i ∈ B}),
      InBase B u ∧ b = WithOne u x ∘ f := by
  refine ⟨fun i => b i.val,fun i => if e : b i ∈ B then .inr ⟨i,e⟩ else .inl (),
    fun i => i.property,?_⟩
  funext i
  by_cases e : b i ∈ B
  · simp [e,WithOne]
  have eq : b i = x := (show b i = x ∨ b i ∈ B from h i).resolve_right e
  simp [WithOne,eq ▸ e,eq]

theorem extend_outer
    (h : ∀ (I J : Type) [Finite I] [Finite J] (b : I → X) (a : J → X),
      InBase B b → InBase A a → FinSatOver D M (WithOne b x) a) :
    SetFS D M (insert x B) A := by
  intro I J _ _ b a hb ha
  obtain ⟨u,f,hu,e⟩ := inserted_tuple hb
  rw [e]
  exact fs_restrict (f := f) (g := id) (h _ _ _ _ hu ha)

theorem extend_inner
    (h : ∀ (I J : Type) [Finite I] [Finite J] (b : I → X) (a : J → X),
      InBase B b → InBase A a → FinSatOver D M b (WithOne a x)) :
    SetFS D M B (insert x A) := by
  intro I J _ _ b a hb ha
  obtain ⟨u,f,hu,e⟩ := inserted_tuple ha
  rw [e]
  exact fs_restrict (f := id) (g := f) (h _ _ _ _ hb hu)

def Splittable (D : StructureOn L X) (M : Set X) (x : X) :=
  ∀ (I J : Type) [Finite I] [Finite J] (b : I → X) (a : J → X),
    FinSatOver D M b a → FinSatOver D M (WithOne b x) a ∨ FinSatOver D M b (WithOne a x)

theorem maximal_split (h : MaxSides D M B A) (step : Splittable D M x) : x ∈ B ∪ A := by
  by_contra bad
  have outer := mt (h.outer x) (show x ∉ B from fun e => bad (Or.inl e))
  have inner := mt (h.inner x) (show x ∉ A from fun e => bad (Or.inr e))
  apply outer
  apply extend_outer
  intro I J _ _ b a hb ha
  by_contra no
  apply inner
  apply extend_inner
  intro V W _ _ v w hv hw
  have u : InBase B (Sum.elim b v) := by rintro (i|i); exact hb i; exact hv i
  have t : InBase A (Sum.elim a w) := by rintro (i|i); exact ha i; exact hw i
  rcases step _ _ _ _ (h.fs _ _ _ _ u t) with left|right
  · apply (no _).elim
    rw [show WithOne b x = WithOne (Sum.elim b v) x ∘ Sum.map id Sum.inl by
      funext i; cases i <;> rfl]
    exact fs_restrict (g := Sum.inl) left
  rw [show WithOne w x = WithOne (Sum.elim a w) x ∘ Sum.map id Sum.inr by
    funext i; cases i <;> rfl]
  exact fs_restrict (f := Sum.inr) right

end SparseFO
