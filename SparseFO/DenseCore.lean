module
public import SparseFO.Deletion
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max

@[expose] public section
open Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X : Type} {E : X → X → Prop} {s u : Finset X} {d t : ℕ}

/-- Ordered incidence count. Each edge of a simple graph contributes twice. -/
def IncCount (E : X → X → Prop) (s u : Finset X) :=
  ∑ x ∈ s, (u.filter (E x)).card

theorem sum_indicator (s : Finset X) (p : X → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by
  rw [← sum_filter]
  simp

theorem incidence_product (s u : Finset X) (E : X → X → Prop) :
    ((s ×ˢ u).filter fun e => E e.1 e.2).card = IncCount E s u := by
  rw [sum_indicator,sum_product]
  exact sum_congr rfl fun _ _ => (sum_indicator _ _).symm

theorem incidence_swap (h : Simple E) (s u : Finset X) :
    IncCount E s u = IncCount E u s := by
  unfold IncCount
  simp_rw [sum_indicator]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [show E y x = E x y from propext ⟨h.2 _ _,h.2 _ _⟩]

theorem incidence_delete (h : Simple E) {x : X} (hx : x ∈ s) :
    IncCount E s s ≤ IncCount E (s.erase x) (s.erase x) + 2 * (s.filter (E x)).card := by
  have split (v : Finset X) :
      IncCount E s v = IncCount E (s.erase x) v + (v.filter (E x)).card :=
    (sum_erase_add s (fun y => (v.filter (E y)).card) hx).symm
  have sub : ((s.erase x).filter (E x)).card ≤ (s.filter (E x)).card :=
    card_le_card (filter_subset_filter _ (erase_subset _ _))
  rw [split,incidence_swap h _ s,split]
  omega

theorem high_core (h : Simple E) (dense : 10*d*s.card < IncCount E s s) :
    ∃ v ⊆ s, v.Nonempty ∧ ∀ x ∈ v, 5*d ≤ (v.filter (E x)).card := by
  let P := fun v : Finset X => 10*d*v.card < IncCount E v v
  obtain ⟨v,hv,least⟩ := exists_min_image (s.powerset.filter P) card
    ⟨s,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,dense⟩⟩
  obtain ⟨sub,big⟩ := mem_filter.mp hv
  have sub' := mem_powerset.mp sub
  refine ⟨v,sub',?_,?_⟩
  · by_contra hn
    simp [P,IncCount,not_nonempty_iff_eq_empty.mp hn] at big
  intro x hx
  by_contra! small
  have drop := incidence_delete h hx
  have eq := card_erase_add_one hx
  have saved : 10*d*v.card = 10*d*(v.erase x).card + 10*d := by
    conv => lhs; rw [← eq,Nat.mul_succ]
  unfold P at big
  have better : P (v.erase x) := by unfold P; omega
  have := least _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset x v).trans sub'),better⟩)
  omega

/-- Capped neighbor counts let us construct a small set without random sampling. -/
def Credit (E : X → X → Prop) (t : ℕ) (s u : Finset X) :=
  ∑ y ∈ s, min t (u.filter (E y)).card

def Deficient (E : X → X → Prop) (t : ℕ) (s u : Finset X) :=
  s.filter fun y => (u.filter (E y)).card < t

theorem credit_gain (h : Simple E) {x : X} (fresh : x ∉ u) :
    Credit E t s u + ((Deficient E t s u).filter (E x)).card ≤
    Credit E t s (insert x u) := by
  unfold Deficient Credit
  rw [filter_filter,sum_indicator,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have no : x ∉ u.filter (E y) := fun a => fresh (mem_filter.mp a).1
  rw [filter_insert]
  by_cases a : E y x
  · rw [ite_eq_left a,card_insert_of_notMem no]
    split <;> omega
  rw [ite_eq_right a,ite_eq_right (fun b => a (h.2 _ _ b.2)),Nat.add_zero]

theorem credit_max (h : Simple E) (s : Finset X) (d t : ℕ) :
    ∃ u ⊆ s, d*u.card ≤ s.card*t ∧
      ∀ x ∈ s, x ∉ u → ((Deficient E t s u).filter (E x)).card ≤ d := by
  let P := fun u : Finset X => d*u.card ≤ Credit E t s u
  obtain ⟨u,hu,top⟩ := exists_max_image (s.powerset.filter P) card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [P]⟩⟩
  obtain ⟨sub,ok⟩ := mem_filter.mp hu
  have sub' := mem_powerset.mp sub
  refine ⟨u,sub',le_trans ok ?_,?_⟩
  · simpa only [Credit,smul_eq_mul] using
      sum_le_card_nsmul s (fun y => min t (u.filter (E y)).card) t (fun _ _ => min_le_left _ _)
  intro x hx fresh
  by_contra! large
  have win : P (insert x u) := by
    unfold P
    rw [card_insert_of_notMem fresh,Nat.mul_succ]
    exact le_trans (Nat.add_le_add ok large.le) (credit_gain h fresh)
  have := top _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx sub'),win⟩)
  rw [card_insert_of_notMem fresh] at this
  omega

theorem few_deficient (h : Simple E) (hd : 0 < d) (ht : t ≤ d)
    (deg : ∀ y ∈ s, 5*d ≤ (s.filter (E y)).card)
    (small : ∀ x ∈ s, x ∉ u → ((Deficient E t s u).filter (E x)).card ≤ d) :
    4 * (Deficient E t s u).card ≤ s.card := by
  let b := Deficient E t s u
  have lo : b.card * (4*d) ≤ IncCount E b (s \ u) := by
    calc
      _ = ∑ _ ∈ b, 4*d := by simp
      _ ≤ _ := by
        refine sum_le_sum fun y hy => ?_
        obtain ⟨mem,lt⟩ := mem_filter.mp hy
        have a := deg y mem
        have sub : s.filter (E y) ⊆ ((s \ u).filter (E y)) ∪ (u.filter (E y)) := by
          intro x hx
          obtain ⟨xs,ex⟩ := mem_filter.mp hx
          by_cases xu : x ∈ u
          · exact mem_union_right _ (mem_filter.mpr ⟨xu,ex⟩)
          exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨xs,xu⟩,ex⟩)
        have := (card_le_card sub).trans (card_union_le _ _)
        omega
  rw [incidence_swap h,← Nat.mul_assoc,Nat.mul_comm b.card] at lo
  have hi : IncCount E (s \ u) b ≤ (s \ u).card * d := by
    simpa only [IncCount,smul_eq_mul] using sum_le_card_nsmul (s \ u)
      (fun x => (b.filter (E x)).card) d (fun x hx => small x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)
  exact le_trans (Nat.le_of_mul_le_mul_right (lo.trans hi) hd) (card_le_card sdiff_subset)

theorem many_witnesses (h : Simple E) (hd : 0 < d) (ht : 4*t ≤ d)
    (deg : ∀ y ∈ s, 5*d ≤ (s.filter (E y)).card) :
    ∃ u ⊆ s, ∃ b ⊆ s, Disjoint b u ∧ d*u.card ≤ s.card*t ∧ s.card ≤ 2*b.card ∧
      ∀ y ∈ b, t ≤ (u.filter (E y)).card := by
  obtain ⟨u,sub,size,small⟩ := credit_max h s d t
  have few := few_deficient h hd (by omega : t ≤ d) deg small
  let bad := Deficient E t s u
  let b := s \ (bad ∪ u)
  have trim : 4*u.card ≤ s.card := by
    apply Nat.le_of_mul_le_mul_left _ hd
    calc
      d*(4*u.card) = 4*(d*u.card) := Nat.mul_left_comm _ _ _
      _ ≤ 4*(s.card*t) := Nat.mul_le_mul_left _ size
      _ = s.card*(4*t) := Nat.mul_left_comm _ _ _
      _ ≤ s.card*d := Nat.mul_le_mul_left _ ht
      _ = _ := Nat.mul_comm _ _
  refine ⟨u,sub,b,sdiff_subset,?_,size,?_,?_⟩
  · exact disjoint_left.mpr fun _ a e => (mem_sdiff.mp a).2 (mem_union_right _ e)
  · have := card_le_card_sdiff_add_card (s := s) (t := bad ∪ u)
    have := card_union_le bad u
    change 4*bad.card ≤ _ at few
    unfold b
    omega
  intro y hy
  obtain ⟨ys,no⟩ := mem_sdiff.mp hy
  exact le_of_not_gt fun lt => no (mem_union_left _ (mem_filter.mpr ⟨ys,lt⟩))

end
end SparseFO
