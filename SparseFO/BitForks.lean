module
public import SparseFO.Logic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
open Finset Function
open scoped Classical
namespace SparseFO
noncomputable section
variable {I : Type} {B : Type*}

/-- Materialize both subtrees. Each occurrence of a variable controls a
single binary branch. The tables at the leaves need no run-time keys. -/
def expandBits (fork : I → B → B → B) (leaf : (I → Bool) → B) :
    List I → (I → Bool) → B
  | [], a => leaf a
  | i :: l, a => fork i (expandBits fork leaf l (update a i true))
      (expandBits fork leaf l (update a i false))

def tabulateBits [Fintype I] (fork : I → B → B → B) (leaf : (I → Bool) → B) :=
  expandBits fork leaf univ.toList (fun _ => false)

theorem expand_read {V : Type*} (run : B → V) (fork : I → B → B → B)
    (a : I → Bool) (step : ∀ i p q, run (fork i p q) = if a i then run p else run q)
    (leaf : (I → Bool) → B) (l : List I) (v : I → Bool) (h : ∀ i, i ∉ l → v i = a i) :
    run (expandBits fork leaf l v) = run (leaf a) := by
  induction l generalizing v with
  | nil => rw [expandBits, show v = a from funext (fun i => h i (by simp))]
  | cons i l ih =>
    rw [expandBits,step]
    split <;> apply ih <;> intro j m <;> by_cases e : j = i
    all_goals first | subst j; simp_all | rw [update_of_ne e]; exact h j (by simp [m,e])

theorem all_bits_read [Fintype I] {V : Type*} (run : B → V) (fork : I → B → B → B)
    (a : I → Bool) (step : ∀ i p q, run (fork i p q) = if a i then run p else run q)
    (leaf : (I → Bool) → B) : run (tabulateBits fork leaf) = run (leaf a) :=
  expand_read run fork a step leaf _ _ (by simp)

variable [Fintype I]

def extensionsAt (l : List I) (a : I → Bool) :=
  univ.filter (fun v : I → Bool => ∀ i, i ∉ l → v i = a i)

theorem split_extensions (i : I) (l : List I) (h : i ∉ l) (a : I → Bool) :
    extensionsAt (i :: l) a =
      extensionsAt l (update a i true) ∪ extensionsAt l (update a i false) ∧
    Disjoint (extensionsAt l (update a i true)) (extensionsAt l (update a i false)) := by
  have test (v : I → Bool) (b : Bool) : v ∈ extensionsAt l (update a i b) ↔
      v ∈ extensionsAt (i::l) a ∧ v i = b := by
    simp only [extensionsAt,mem_filter,mem_univ,true_and]
    constructor
    · intro t
      refine ⟨fun j u => ?_,by simpa using t i h⟩
      simp only [List.mem_cons,not_or] at u
      rw [t j u.2,update_of_ne u.1]
    rintro ⟨t,e⟩ j m
    by_cases f : j = i
    · subst j; simp [e]
    rw [update_of_ne f,t j (by simp [f,m])]
  constructor
  · ext v
    rw [mem_union,test,test]
    cases v i <;> simp
  rw [disjoint_left]
  intro v u e
  exact (by decide : true ≠ false) ((test v true |>.mp u).2.symm.trans (test v false |>.mp e).2)

theorem expand_sum (size : B → ℕ) (fork : I → B → B → B)
    (step : ∀ i p q, size (fork i p q) = size p + size q)
    (leaf : (I → Bool) → B) (l : List I) (a : I → Bool) (h : l.Nodup) :
    size (expandBits fork leaf l a) = ∑ v ∈ extensionsAt l a, size (leaf v) := by
  induction l generalizing a with
  | nil =>
    have e : extensionsAt [] a = {a} := by
      ext v; simp [extensionsAt,funext_iff]
    rw [expandBits,e,sum_singleton]
  | cons i l ih =>
    obtain ⟨m,d⟩ := List.nodup_cons.mp h
    obtain ⟨u,v⟩ := split_extensions i l m a
    rw [expandBits,step,ih _ d,ih _ d,u,sum_union v]

theorem all_bits_sum (size : B → ℕ) (fork : I → B → B → B)
    (step : ∀ i p q, size (fork i p q) = size p + size q)
    (leaf : (I → Bool) → B) :
    size (tabulateBits fork leaf) = ∑ v, size (leaf v) := by
  rw [tabulateBits,expand_sum size fork step _ _ _ (nodup_toList _)]
  simp [extensionsAt]

end
end SparseFO
