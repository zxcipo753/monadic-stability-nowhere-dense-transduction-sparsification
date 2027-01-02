module
public import SparseFO.DenseCore
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
open Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X : Type} {R : X → X → Prop} {A B U : Finset X} {r d p : ℕ}

def Missed (R : X → X → Prop) (B U : Finset X) :=
  B.filter fun y => (U.filter (R y)).card = 0

def Isolated (R : X → X → Prop) (B U : Finset X) :=
  B.filter fun y => (U.filter (R y)).card = 1

def Load (R : X → X → Prop) (B : Finset X) (x : X) :=
  (B.filter fun y => R y x).card

theorem sum_load (R : X → X → Prop) (B U : Finset X) :
    ∑ x ∈ U, Load R B x = IncCount R B U := by
  unfold Load IncCount
  simp_rw [sum_indicator]
  rw [sum_comm]

theorem missed_insert (R : X → X → Prop) (B U : Finset X) (x : X) :
    (Missed R B (insert x U)).card + Load R (Missed R B U) x = (Missed R B U).card := by
  have split : Missed R B (insert x U) = (Missed R B U).filter (fun y => ¬ R y x) := by
    ext y
    by_cases a : R y x <;> simp [Missed,filter_insert,a]
  rw [split,Nat.add_comm]
  exact card_filter_add_card_filter_not _

theorem balanced_sample (R : X → X → Prop) (B A : Finset X) :
    ∃ U ⊆ A, 2*IncCount R B U + 3*(Missed R B U).card ≤ 3*B.card ∧
      ∀ x ∈ A, 3*Load R (Missed R B U) x ≤ 2*Load R B x := by
  let good := fun U => 2*IncCount R B U + 3*(Missed R B U).card ≤ 3*B.card
  obtain ⟨U,hu,top⟩ := exists_max_image (A.powerset.filter good) card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [good,IncCount,Missed]⟩⟩
  obtain ⟨mem,budget⟩ := mem_filter.mp hu
  have sub := mem_powerset.mp mem
  refine ⟨U,sub,budget,?_⟩
  intro x hx
  by_cases v : x ∈ U
  · have eq := missed_insert R B U x
    rw [insert_eq_of_mem v] at eq
    omega
  by_contra! bad
  have eq := missed_insert R B U x
  have better : good (insert x U) := by
    unfold good at budget ⊢
    rw [← sum_load,sum_insert v,sum_load]
    omega
  have := top _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx sub),better⟩)
  rw [card_insert_of_notMem v] at this
  omega

theorem count_isolated (R : X → X → Prop) (B U : Finset X) :
    2*B.card ≤ IncCount R B U + 2*(Missed R B U).card + (Isolated R B U).card := by
  unfold IncCount Missed Isolated
  rw [sum_indicator B (fun y => (U.filter (R y)).card = 0),
    sum_indicator B (fun y => (U.filter (R y)).card = 1),mul_sum,← sum_add_distrib,
    ← sum_add_distrib]
  calc
    _ = ∑ _ ∈ B, 2 := by simp [Nat.mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro y hy
      split <;> split <;> omega

theorem scale_sample (hd : 0 < d) (hr : 0 < r)
    (sizes : ∀ y ∈ B, d ≤ (A.filter (R y)).card ∧ (A.filter (R y)).card ≤ d*r) :
    ∃ U ⊆ A, B.card ≤ (6*r)*(Isolated R B U).card := by
  obtain ⟨U,sub,ok,load⟩ := balanced_sample R B A
  let M := Missed R B U
  let H := B \ M
  have mb : M ⊆ B := filter_subset _ _
  have total : H.card + M.card = B.card := card_sdiff_add_card_eq_card mb
  have charges (x) (hx : x ∈ A) : Load R M x ≤ 2*Load R H x := by
    have e : Load R H x + Load R M x = Load R B x := by
      unfold Load H
      rw [show (B \ M).filter (fun y => R y x) = (B.filter fun y => R y x) \ (M.filter fun y => R y x) by
        ext y; simp; tauto]
      exact card_sdiff_add_card_eq_card (filter_subset_filter _ mb)
    have l : 3*Load R M x ≤ 2*Load R B x := load x hx
    omega
  have bound : IncCount R M A ≤ 2*IncCount R H A := by
    rw [← sum_load,← sum_load,mul_sum]
    exact sum_le_sum charges
  have lo : M.card*d ≤ IncCount R M A := by
    calc
      _ = ∑ _ ∈ M, d := by simp
      _ ≤ _ := sum_le_sum fun y hy => (sizes _ (mb hy)).1
  have hi : IncCount R H A ≤ H.card*(d*r) := by
    simpa only [IncCount,smul_eq_mul] using sum_le_card_nsmul H
      (fun y => (A.filter (R y)).card) (d*r) (fun y hy => (sizes y (mem_sdiff.mp hy).1).2)
  have miss : M.card ≤ 2*(r*H.card) := by
    apply Nat.le_of_mul_le_mul_right _ hd
    calc
      _ ≤ 2*(H.card*(d*r)) := lo.trans (bound.trans (Nat.mul_le_mul_left _ hi))
      _ = _ := by ac_rfl
  have h1 : H.card ≤ r*H.card := Nat.le_mul_of_pos_left _ hr
  have h2 : H.card ≤ 2*(Isolated R B U).card := by
    have cnt := count_isolated R B U
    unfold M at total
    omega
  have := Nat.mul_le_mul_left r h2
  rw [Nat.mul_left_comm r 2] at this
  refine ⟨U,sub,?_⟩
  rw [Nat.mul_assoc]
  omega

/-- Group by powers of a variable radix. A fixed number of groups suffices
when the radix is a small power of the size of the ground set. -/
theorem unary_sample (hr : 0 < r)
    (sizes : ∀ y ∈ B, 0 < (A.filter (R y)).card ∧ (A.filter (R y)).card < r^p) :
    ∃ U ⊆ A, B.card ≤ (p*(6*r))*(Isolated R B U).card := by
  induction p generalizing B with
  | zero =>
    have empty : B = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy => by
      obtain ⟨pos,lt⟩ := sizes y hy
      rw [pow_zero] at lt
      omega
    exact ⟨∅,empty_subset _,by simp [empty]⟩
  | succ p ih =>
    let test := fun y => (A.filter (R y)).card < r^p
    let C := B.filter test
    let H := B.filter fun y => ¬ test y
    obtain ⟨U,ua,small⟩ := ih (B := C) fun y hy =>
      ⟨(sizes y (mem_filter.mp hy).1).1,(mem_filter.mp hy).2⟩
    obtain ⟨V,va,high⟩ := scale_sample (A := A) (B := H) (R := R) (Nat.pow_pos hr : 0 < r^p) hr
      (fun y hy => ⟨le_of_not_gt (mem_filter.mp hy).2,
        (pow_succ r p ▸ (sizes y (mem_filter.mp hy).1).2.le)⟩)
    have left := card_le_card (filter_subset_filter (fun y => (U.filter (R y)).card = 1)
      (show C ⊆ B from filter_subset _ _))
    have right := card_le_card (filter_subset_filter (fun y => (V.filter (R y)).card = 1)
      (show H ⊆ B from filter_subset _ _))
    obtain ⟨W,wa,best⟩ := exists_max_image A.powerset (fun W => (Isolated R B W).card)
      ⟨A,mem_powerset.mpr Subset.rfl⟩
    refine ⟨W,mem_powerset.mp wa,?_⟩
    rw [Nat.succ_mul,Nat.add_mul,← card_filter_add_card_filter_not (s := B) test]
    exact Nat.add_le_add
      (small.trans (Nat.mul_le_mul_left _ (left.trans (best U (mem_powerset.mpr ua)))))
      (high.trans (Nat.mul_le_mul_left _ (right.trans (best V (mem_powerset.mpr va)))))

end
end SparseFO
