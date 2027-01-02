module
public import SparseFO.Subsets
public import SparseFO.Ultra
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Sum.Order

@[expose] public section
open Filter Finset
open scoped Classical
namespace SparseFO

abbrev StageOf (K : Type) := Finset K × ℕ
abbrev ColorTest (K : Type) := Σ n : ℕ, ∀ a : StageOf K, (Fin n → Fin a.2) → Prop

structure Placement (K J : Type) where
  stage : StageOf K
  pos : J → Fin stage.2

variable {K J : Type} [LinearOrder J]

/-- The size works uniformly in the finite model and all its tables. -/
theorem thin_many (t : Finset (ColorTest K)) (m : ℕ) :
    ∃ n, ∀ a : StageOf K, a.2 = n → ∃ v : Fin m → Fin a.2, StrictMono v ∧
      ∀ c ∈ t, ∀ f g : Fin c.1 → Fin m, StrictMono f → StrictMono g →
        (c.2 a (v ∘ f) ↔ c.2 a (v ∘ g)) := by
  classical
  induction t using Finset.induction_on generalizing m with
  | empty =>
    refine ⟨m,fun a h => ?_⟩
    subst m
    exact ⟨id,strictMono_id,by simp⟩
  | @insert c t _ ih =>
    obtain ⟨r,hr⟩ := slot_ramsey Bool c.1 m
    obtain ⟨n,hn⟩ := ih r
    refine ⟨n,fun a h => ?_⟩
    obtain ⟨u,hu,d⟩ := hn a h
    obtain ⟨v,hv,b,e⟩ := hr (fun w => decide (c.2 a (u ∘ w)))
    refine ⟨u ∘ v,hu.comp hv,fun test ht f g hf hg => ?_⟩
    rcases mem_insert.mp ht with rfl|ht
    · have eq := (e f hf).trans (e g hg).symm
      exact (decide_eq_decide.mp eq)
    exact d test ht _ _ (hv.comp hf) (hv.comp hg)

def Conforms (s : Finset K) (t : Finset (ColorTest K)) (F : Finset J)
    (w : Placement K J) :=
  s ⊆ w.stage.1 ∧ StrictMonoOn w.pos (↑F : Set J) ∧
  ∀ c ∈ t, ∀ f g : Fin c.1 → J, StrictMono f → StrictMono g →
    (∀ i, f i ∈ F) → (∀ i, g i ∈ F) →
    (c.2 w.stage (w.pos ∘ f) ↔ c.2 w.stage (w.pos ∘ g))

theorem place_indices (s : Finset K) (t : Finset (ColorTest K)) (F : Finset J) :
    ∃ w, Conforms s t F w := by
  classical
  obtain ⟨n,hn⟩ := thin_many t (F.card+1)
  obtain ⟨v,hv,h⟩ := hn (s,n) rfl
  let e := (F.orderIsoOfFin rfl).symm
  let j := fun z => if hz : z ∈ F then (e ⟨z,hz⟩).succ else (0 : Fin (F.card+1))
  have mj : StrictMonoOn j (↑F : Set J) := by
    intro x hx y hy lt
    have ne : (⟨x,hx⟩ : ↥F) < ⟨y,hy⟩ := lt
    simpa [j,show x ∈ F from hx,show y ∈ F from hy] using e.strictMono ne
  refine ⟨⟨(s,n),v ∘ j⟩,Subset.rfl,fun _ hx _ hy lt => hv (mj hx hy lt),?_⟩
  intro c hc f g hf hg af ag
  exact h c hc (j ∘ f) (j ∘ g) (fun a b lt => mj (af a) (af b) (hf lt))
    (fun a b lt => mj (ag a) (ag b) (hg lt))

structure IndexLaw (u : Ultrafilter (Placement K J)) : Prop where
  contains : ∀ k, Mean u (fun w => k ∈ w.stage.1)
  order : ∀ {n} (f : Fin n → J), StrictMono f → Mean u (fun w => StrictMono (w.pos ∘ f))
  same : ∀ {n} (f g : Fin n → J), StrictMono f → StrictMono g →
    ∀ R : ∀ a : StageOf K, (Fin n → Fin a.2) → Prop,
    (Mean u (fun w => R w.stage (w.pos ∘ f)) ↔ Mean u (fun w => R w.stage (w.pos ∘ g)))

theorem index_limit (K J : Type) [LinearOrder J] :
    ∃ u : Ultrafilter (Placement K J), IndexLaw u := by
  classical
  let A := Finset K × Finset (ColorTest K) × Finset J
  choose w hw using fun a : A => place_indices a.1 a.2.1 a.2.2
  let v := Ultrafilter.of (atTop : Filter A)
  have high (s t F) : ∀ᶠ a in (v : Filter A), (s,t,F) ≤ a :=
    (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  refine ⟨v.map w,?_,?_,?_⟩
  · intro k
    rw [Mean,Ultrafilter.coe_map,eventually_map]
    exact (high {k} ∅ ∅).mono fun a h => (hw a).1 (h.1 (mem_singleton_self _))
  · intro n f hf
    rw [Mean,Ultrafilter.coe_map,eventually_map]
    refine (high ∅ ∅ (univ.image f)).mono fun a h x y lt => ?_
    exact (hw a).2.1 (h.2.2 (mem_image_of_mem f (mem_univ x)))
      (h.2.2 (mem_image_of_mem f (mem_univ y))) (hf lt)
  intro n f g hf hg R
  simp only [Mean,Ultrafilter.coe_map,eventually_map]
  let c : ColorTest K := ⟨n,R⟩
  apply eventually_congr
  exact (high ∅ {c} (univ.image f ∪ univ.image g)).mono fun a h =>
    (hw a).2.2 c (h.2.1 (mem_singleton_self _)) f g hf hg
      (fun i => h.2.2 (mem_union_left _ (mem_image_of_mem f (mem_univ i))))
      (fun i => h.2.2 (mem_union_right _ (mem_image_of_mem g (mem_univ i))))

end SparseFO
