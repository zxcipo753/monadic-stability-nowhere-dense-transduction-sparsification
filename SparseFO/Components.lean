module
public import SparseFO.Products

@[expose] public section
open Filter
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {X I J : Type} {D : StructureOn L X} {M : Set X} {K : Structures L}

abbrev Point (x : X) : Unit → X := fun _ => x

def Depends (D : StructureOn L X) (M : Set X) (x y : {x // x ∉ M}) :=
  ¬ IndependentOver D M (Point x.val) (Point y.val)

theorem dependence_equivalence (low : SingletonBounds K) (mem : K X D) (el : ElementaryBase D M) :
    Equivalence (Depends D M) := by
  refine ⟨fun x => outside_dependent x.property,?_,?_⟩
  · intro x y h g
    exact h (independent_symm low mem g)
  intro x y z xy yz xz
  rcases add_one_real low mem el _ _ y.val xz with a|b
  · exact yz (independent_pre a Sum.inl id)
  exact xy (independent_pre b id Sum.inl)

theorem join_left [Finite I] [Finite J] (low : SingletonBounds K) (mem : K X D)
    (el : ElementaryBase D M) {a : I → X} {b : J → X} {x : X}
    (h : IndependentOver D M a b) (g : IndependentOver D M (Point x) b) :
    IndependentOver D M (WithOne a x) b := by
  rcases add_one_real low mem el a b x h with done|right
  · exact done
  exact regroup low mem el x right (independent_symm low mem g)

theorem independent_family [Finite I] [Finite J] (low : SingletonBounds K) (mem : K X D)
    (el : ElementaryBase D M) (a : I → X) (b : J → X)
    (h : ∀ i, IndependentOver D M (Point (a i)) b) : IndependentOver D M a b := by
  let _ := Fintype.ofFinite I
  have step (n : ℕ) (u : Fin n → X) (g : ∀ i, IndependentOver D M (Point (u i)) b) :
      IndependentOver D M u b := by
    induction n with
    | zero => exact base_independent el (fun i => i.elim0) _
    | succ n ih =>
      have tail := ih (u ∘ Fin.succ) (fun i => g i.succ)
      have full := join_left low mem el tail (g 0)
      let v : Fin (n+1) → Unit ⊕ Fin n := Fin.cases (.inl ()) Sum.inr
      have eq : WithOne (u ∘ Fin.succ) (u 0) ∘ v = u := by
        funext i
        cases i using Fin.cases <;> rfl
      have out := independent_pre full v id
      rw [eq] at out
      exact out
  let e := Fintype.equivFin I
  have out := independent_pre (step _ (a ∘ e.symm) (fun i => h _)) e id
  simpa [Function.comp_assoc] using out

theorem cross_independence [Finite I] [Finite J] (low : SingletonBounds K) (mem : K X D)
    (el : ElementaryBase D M) (a : I → X) (b : J → X)
    (h : ∀ i j, ∀ hi : a i ∉ M, ∀ hj : b j ∉ M, ¬ Depends D M ⟨a i,hi⟩ ⟨b j,hj⟩) :
    IndependentOver D M a b := by
  apply independent_family low mem el
  intro i
  by_cases hi : a i ∈ M
  · exact base_independent el (fun _ => hi) _
  apply independent_symm low mem
  apply independent_family low mem el
  intro j
  by_cases hj : b j ∈ M
  · exact base_independent el (fun _ => hj) _
  exact independent_symm low mem (not_not.mp (h i j hi hj))

def OnBlock (a : I → X) (s : Finset I) := fun i : ↥s => a i.val

def Partitioned (D : StructureOn L X) (M : Set X) (a : I → X) (s : Finset I) :=
  ∀ i ∈ s, ∀ j ∉ s, ∀ hi : a i ∉ M, ∀ hj : a j ∉ M, ¬ Depends D M ⟨a i,hi⟩ ⟨a j,hj⟩

noncomputable def SelectBlock (s : Finset I) (i : I) : ↥s ⊕ I :=
  if h : i ∈ s then .inl ⟨i,h⟩ else .inr i

theorem integrate_block [Finite I] (low : SingletonBounds K) (mem : K X D)
    (el : ElementaryBase D M) (a : I → X) (s : Finset I)
    (sep : Partitioned D M a s) (P : Ultrafilter (↥s → X)) (hp : Traces D M (OnBlock a s) P)
    {R : (I → X) → Prop} (hR : Over D M R) :
    R a ↔ Mean P (fun x => R (Replace (SelectBlock s) a x)) := by
  let J := {i // i ∉ s}
  let b : J → X := fun i => a i.val
  let f : I → ↥s ⊕ J := fun i => if h : i ∈ s then .inl ⟨i,h⟩ else .inr ⟨i,h⟩
  have ind := cross_independence low mem el (OnBlock a s) b
    (fun i j => sep i.val i.property j.val j.property)
  let B := fun x y => R (Sum.elim x y ∘ f)
  have hb : BinaryOver D M B := by
    have eq (t : ↥s ⊕ J → X) : Sum.elim (t ∘ Sum.inl) (t ∘ Sum.inr) = t := by
      funext k
      cases k <;> rfl
    unfold BinaryOver
    simp only [B,eq]
    exact over_pre hR f
  have zero : Sum.elim (OnBlock a s) b ∘ f = a := by
    funext i
    by_cases h : i ∈ s <;> simp [f,h,OnBlock,b]
  have upd (x : ↥s → X) : Sum.elim x b ∘ f = Replace (SelectBlock s) a x := by
    funext i
    by_cases h : i ∈ s <;> simp [f,h,Replace,SelectBlock,b]
  have e := substitute_left low mem ind hp hb
  simp only [B,zero,upd] at e
  exact e

/-- Successive independent draws of tuple blocks, retaining the original
values on all unlisted coordinates. -/
noncomputable def DrawBlocks (a : I → X) (P : ∀ s : Finset I, Ultrafilter (↥s → X)) :
    List (Finset I) → Ultrafilter (I → X)
  | [] => pure a
  | s :: l => InsertDraw (DrawBlocks a P l) (P s) (SelectBlock s)

theorem component_product [Finite I] (low : SingletonBounds K) (mem : K X D)
    (el : ElementaryBase D M) (a : I → X)
    (P : ∀ s : Finset I, Ultrafilter (↥s → X)) (l : List (Finset I))
    (good : ∀ s ∈ l, Partitioned D M a s ∧ Traces D M (OnBlock a s) (P s)) :
    ∀ R, Over D M R → (R a ↔ Mean (DrawBlocks a P l) R) := by
  induction l with
  | nil =>
    intro R _
    simp [DrawBlocks,Mean]
  | cons s l ih =>
    intro R hR
    obtain ⟨sep,hp⟩ := good s (List.mem_cons_self ..)
    rw [DrawBlocks,inserted,integrate_block low mem el a s sep (P s) hp hR]
    apply eventually_congr
    apply hp.1.mono
    intro x hx
    exact ih (fun t ht => good t (List.mem_cons_of_mem s ht)) _ (over_fix hR (SelectBlock s) hx)

noncomputable def ComponentBlock [Fintype I] (D : StructureOn L X) (M : Set X)
    (a : I → X) (i : I) : Finset I :=
  Finset.univ.filter fun j => ¬ IndependentOver D M (Point (a i)) (Point (a j))

theorem component_closed [Fintype I] (low : SingletonBounds K) (mem : K X D)
    (el : ElementaryBase D M) (a : I → X) (i : I) :
    Partitioned D M a (ComponentBlock D M a i) := by
  intro j hj k hk nj nk dep
  have ij := (Finset.mem_filter.mp hj).2
  have ni : a i ∉ M := fun hi => ij (base_independent el (fun _ => hi) _)
  have ik := (dependence_equivalence low mem el).trans
    (show Depends D M ⟨a i,ni⟩ ⟨a j,nj⟩ from ij) dep
  exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ik⟩)

theorem real_components [Fintype I] (low : SingletonBounds K) (mem : K X D)
    (el : ElementaryBase D M) (a : I → X) :
    Equivalence (Depends D M) ∧
    (∀ i, i ∈ ComponentBlock D M a i ↔ a i ∉ M) ∧
    (∀ i j, j ∈ ComponentBlock D M a i → a j ∉ M) ∧
    ∃ P : ∀ s : Finset I, Ultrafilter (↥s → X),
      (∀ s, Traces D M (OnBlock a s) (P s)) ∧
      ∀ (l : List (Finset I)), (∀ s ∈ l, ∃ i, s = ComponentBlock D M a i) →
        ∀ R, Over D M R → (R a ↔ Mean (DrawBlocks a P l) R) := by
  have eq := dependence_equivalence low mem el
  have out (i j) (h : j ∈ ComponentBlock D M a i) : a j ∉ M :=
    fun hj => (Finset.mem_filter.mp h).2
      (independent_symm low mem (base_independent el (fun _ => hj) _))
  refine ⟨eq,fun i => ⟨out i i,fun hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,outside_dependent hi⟩⟩,out,?_⟩
  choose P hP using fun s : Finset I => traces_exist el (OnBlock a s)
  refine ⟨P,hP,fun l hl => component_product low mem el a P l ?_⟩
  intro s hs
  obtain ⟨i,rfl⟩ := hl s hs
  exact ⟨component_closed low mem el a i,hP _⟩

end SparseFO
