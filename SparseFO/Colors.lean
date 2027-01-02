module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Sum
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section
open Finset
open scoped Classical
namespace SparseFO

noncomputable def prob : ℝ := Real.sqrt 2 - 1

theorem root_two : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem prob_pos : 0 < prob := by
  unfold prob
  nlinarith [root_two,Real.sqrt_nonneg 2]

theorem prob_sum : prob + prob + prob^2 = 1 := by
  unfold prob
  nlinarith [root_two]

noncomputable def mass (i : Fin 3) : ℝ := if i = 2 then prob^2 else prob

variable {T : Type} [DecidableEq T] [Fintype T]

noncomputable def Weight (c : T → Fin 3) := ∏ a, mass (c a)

omit [DecidableEq T] in
theorem weight_nonneg (c : T → Fin 3) : 0 ≤ Weight c := by
  apply prod_nonneg
  intro i _
  unfold mass
  split
  · exact sq_nonneg _
  · exact prob_pos.le

theorem independent (test : T → Fin 3 → Prop) [∀ a, DecidablePred (test a)] :
    (∑ c : T → Fin 3, if ∀ a, test a (c a) then Weight c else 0) =
      ∏ a, ∑ i : Fin 3, if test a i then mass i else 0 := by
  rw [Fintype.prod_sum (κ := fun _ : T => Fin 3)]
  apply sum_congr rfl
  intro c _
  by_cases h : ∀ a, test a (c a)
  · rw [ite_eq_left h]
    exact prod_congr rfl fun a _ => (ite_eq_left (h a)).symm
  · rw [ite_eq_right h]
    obtain ⟨a,ha⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ a) (ite_eq_right ha)).symm

def Keep (i : Fin 3) (c : T → Fin 3) (s : Finset T) := ∀ a, a ∈ s → c a ≠ i
def Tint (c : T → Fin 3) (s : Finset T) := s.filter (fun a => c a = 2)
def Good (c : T → Fin 3) (s t : Finset T) :=
  Keep 0 c s ∧ Keep 1 c t ∧ Tint c s = Tint c t

def Allowed (s t : Finset T) (a : T) (i : Fin 3) :=
  (a ∈ s → i ≠ 0) ∧ (a ∈ t → i ≠ 1) ∧ (i = 2 → (a ∈ s ↔ a ∈ t))

omit [DecidableEq T] [Fintype T] in
theorem good_pointwise (s t : Finset T) (c : T → Fin 3) :
    Good c s t ↔ ∀ a, Allowed s t a (c a) := by
  constructor
  · rintro ⟨l,r,e⟩ a
    refine ⟨l a,r a,fun h => ?_⟩
    have same := Finset.ext_iff.mp e a
    simpa [Tint,h] using same
  · intro h
    refine ⟨fun a => (h a).1,fun a => (h a).2.1,?_⟩
    ext a
    by_cases e : c a = 2
    · simpa [Tint,e] using (h a).2.2 e
    · simp [Tint,e]

omit [Fintype T] in
theorem exact_tint {c : T → Fin 3} {s t : Finset T} (g : Good c s t) :
    s ∩ t = Tint c s := by
  ext a
  simp only [mem_inter,Tint,mem_filter]
  constructor
  · rintro ⟨l,r⟩
    have e := g.1 a l
    have f := g.2.1 a r
    exact ⟨l,by omega⟩
  · rintro ⟨l,h⟩
    exact ⟨l,(((good_pointwise s t c).mp g a).2.2 h).mp l⟩

theorem vertex_mass (i : Fin 3) (side : i = 0 ∨ i = 1) (s : Finset T) :
    (∑ c : T → Fin 3, if Keep i c s then Weight c else 0) = (prob + prob^2)^s.card := by
  classical
  have e := independent (fun a b => a ∈ s → b ≠ i)
  refine Eq.trans ?_ (e.trans ?_)
  · apply sum_congr rfl
    intro c _
    unfold Keep
    split <;> simp_all
  have single (a : T) : (∑ b : Fin 3, if a ∈ s → b ≠ i then mass b else 0) =
      if a ∈ s then prob + prob^2 else 1 := by
    by_cases h : a ∈ s
    · rcases side with rfl|rfl <;> norm_num [Fin.sum_univ_succ,mass,h]
    · norm_num [Fin.sum_univ_succ,mass,h]
      linarith [prob_sum]
  simp_rw [single]
  rw [← prod_filter]
  simp

theorem edge_mass (s t : Finset T) :
    (∑ c : T → Fin 3, if Good c s t then Weight c else 0) = prob^s.card * prob^t.card := by
  classical
  simp_rw [good_pointwise]
  refine (independent (Allowed s t)).trans ?_
  have single (a : T) : (∑ b : Fin 3, if Allowed s t a b then mass b else 0) =
      (if a ∈ s then prob else 1) * (if a ∈ t then prob else 1) := by
    by_cases l : a ∈ s <;> by_cases r : a ∈ t <;>
      norm_num [Fin.sum_univ_succ,Allowed,mass,l,r,pow_two]
    nlinarith [prob_sum]
  simp_rw [single]
  rw [prod_mul_distrib,← prod_filter,← prod_filter]
  simp

end SparseFO
