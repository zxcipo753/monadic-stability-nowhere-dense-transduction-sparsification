module
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Filter.AtTopBot.Finset
public import Mathlib.Data.Fintype.Card

@[expose] public section
open Filter

namespace SparseFO

variable {X Y : Type*}

/-- Definition S1.1, with a non-strict order including its diagonal. -/
def Ladder (D : X → Y → Prop) (n : ℕ) : Prop :=
  ∃ a : Fin n → X, ∃ b : Fin n → Y, ∀ i j, D (a i) (b j) ↔ i ≤ j

theorem ladder_flip {D : X → Y → Prop} {n : ℕ} (h : Ladder (flip D) n) :
    Ladder D n := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨b ∘ Fin.rev, a ∘ Fin.rev, fun i j => (h j.rev i.rev).trans Fin.rev_le_rev⟩

/-- A difference of iterated limits gives ladders even inside any two large sets. -/
theorem order_from_limits (D : X → Y → Prop) (P : Ultrafilter X) (Q : Ultrafilter Y)
    (pos : ∀ᶠ x in (P : Filter X), ∀ᶠ y in (Q : Filter Y), D x y)
    (neg : ¬ ∀ᶠ y in (Q : Filter Y), ∀ᶠ x in (P : Filter X), D x y)
    (n : ℕ) (s : X → Prop) (t : Y → Prop)
    (hs : ∀ᶠ x in (P : Filter X), s x) (ht : ∀ᶠ y in (Q : Filter Y), t y) :
    ∃ a : Fin n → X, ∃ b : Fin n → Y, (∀ i, s (a i)) ∧ (∀ j, t (b j)) ∧
      ∀ i j, D (a i) (b j) ↔ i ≤ j := by
  induction n generalizing s t with
  | zero => exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun j => j.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨x,sx,hx⟩ := (hs.and pos).exists
    obtain ⟨y,⟨ty,xy⟩,hy⟩ := ((ht.and hx).and (Ultrafilter.eventually_not.mpr neg)).exists
    obtain ⟨a,b,ha,hb,hab⟩ := ih _ _ (hs.and (Ultrafilter.eventually_not.mpr hy)) (ht.and hx)
    refine ⟨Fin.cons x a, Fin.cons y b, ?_, ?_, ?_⟩
    · exact Fin.cases sx fun i => (ha i).1
    · exact Fin.cases ty fun j => (hb j).1
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · simp [xy]
      · rename_i j
        simp [(hb j).2]
      · rename_i i
        simp [(ha i).2]
      · simp [hab]

theorem limits_commute {D : X → Y → Prop} {n : ℕ} (h : ¬ Ladder D n)
    (P : Ultrafilter X) (Q : Ultrafilter Y) :
    (∀ᶠ x in (P : Filter X), ∀ᶠ y in (Q : Filter Y), D x y) ↔
    (∀ᶠ y in (Q : Filter Y), ∀ᶠ x in (P : Filter X), D x y) := by
  constructor
  · intro pos
    by_contra neg
    obtain ⟨a,b,_,_,e⟩ := order_from_limits D P Q pos neg n _ _ univ_mem univ_mem
    exact h ⟨a,b,e⟩
  · intro pos
    by_contra neg
    obtain ⟨a,b,_,_,e⟩ := order_from_limits (flip D) Q P pos neg n _ _ univ_mem univ_mem
    exact h (ladder_flip ⟨a,b,e⟩)

theorem limit_finite {D : X → Y → Prop} {n : ℕ} (h : ¬ Ladder D n)
    (P : Ultrafilter X) :
    ∃ s : Finset X, ∀ y z, (∀ x ∈ s, D x y ↔ D x z) →
      ((∀ᶠ x in (P : Filter X), D x y) ↔ ∀ᶠ x in (P : Filter X), D x z) := by
  classical
  let F := fun y => ∀ᶠ x in (P : Filter X), D x y
  by_contra bad
  have pair : ∀ s : Finset X, ∃ y z, (∀ x ∈ s, D x y ↔ D x z) ∧ F y ∧ ¬ F z := by
    intro s
    by_contra hn
    exact bad ⟨s, fun y z e =>
      ⟨fun hy => Classical.byContradiction fun hz => hn ⟨y,z,e,hy,hz⟩,
       fun hz => Classical.byContradiction fun hy => hn ⟨z,y,fun x hx => (e x hx).symm,hz,hy⟩⟩⟩
  choose y z agree using pair
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  have eq : ∀ x, (∀ᶠ s in (U : Filter (Finset X)), D x (y s)) ↔
      ∀ᶠ s in (U : Filter (Finset X)), D x (z s) := by
    intro x
    have large : ∀ᶠ s in (U : Filter (Finset X)), {x} ⊆ s :=
      (eventually_ge_atTop ({x} : Finset X)).filter_mono (Ultrafilter.of_le _)
    exact eventually_congr (large.mono fun s hs => (agree s).1 x (hs (by simp)))
  have hy := limits_commute h P (U.map y)
  have hz := limits_commute h P (U.map z)
  simp only [Ultrafilter.coe_map, eventually_map] at hy hz
  have py := hy.mpr (Eventually.of_forall fun s => (agree s).2.1)
  have pz := hz.mp (py.mono fun x hx => (eq x).mp hx)
  obtain ⟨s,hs⟩ := pz.exists
  exact (agree s).2.2 hs

end SparseFO
