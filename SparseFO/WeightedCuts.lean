module
public import SparseFO.BallTraces

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X : Type} [Fintype X] {R : X → X → Prop} {w : X → ℕ}
  {U : Finset X} {S : Finset (X × X)} {m : ℕ}

def Disagrees (R : X → X → Prop) (e : X × X) (z : X) :=
  ¬ (R e.1 z ↔ R e.2 z)

def Fee (R : X → X → Prop) (w : X → ℕ) (e : X × X) :=
  ∑ z, if Disagrees R e z then w z else 0

def Remain (R : X → X → Prop) (S : Finset (X × X)) (A : Finset X) :=
  S.filter fun e => ∀ z ∈ A, ¬ Disagrees R e z

theorem weighted_cut (high : ∀ e ∈ S, ∑ z, w z < m * Fee R w e) (ne : S.Nonempty) :
    ∃ z, S.card ≤ m * (S.filter fun e => Disagrees R e z).card := by
  by_contra! bad
  have a : S.card * ∑ z, w z < m * ∑ e ∈ S, Fee R w e := by
    rw [← smul_eq_mul,← sum_const,mul_sum]
    exact sum_lt_sum_of_nonempty ne high
  apply a.not_ge
  unfold Fee
  rw [sum_comm,mul_sum,mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [← sum_filter,sum_const,smul_eq_mul,← mul_assoc]
  exact Nat.mul_le_mul_right _ (bad z).le

theorem collect_cuts (high : ∀ e ∈ S, ∑ z, w z < m * Fee R w e) (i : ℕ) :
    ∃ A : Finset X, A.card ≤ i ∧ (m+i)*(Remain R S A).card ≤ m*S.card := by
  induction i with
  | zero => exact ⟨∅,by simp,by simp [Remain]⟩
  | succ i ih =>
    obtain ⟨A,c,b⟩ := ih
    let V := Remain R S A
    by_cases h : V.Nonempty
    · obtain ⟨z,t⟩ := weighted_cut (S := V) (R := R) (w := w) (m := m)
        (fun e u => high e (mem_filter.mp u).1) h
      have split : (V.filter fun e => Disagrees R e z).card + (Remain R S (insert z A)).card =
          V.card := by
        have eq : Remain R S (insert z A) = V.filter fun e => ¬ Disagrees R e z := by
          ext e
          simp only [Remain,V,mem_filter,forall_mem_insert]
          tauto
        rw [eq,card_filter_add_card_filter_not]
      refine ⟨insert z A,(card_insert_le _ _).trans (Nat.add_le_add_right c _),le_trans ?_ b⟩
      change (m+i.succ)*(Remain R S (insert z A)).card ≤ (m+i)*V.card
      have e := congrArg (m * ·) split
      rw [mul_add] at e
      rw [Nat.succ_eq_add_one,← Nat.add_assoc,add_mul,one_mul,add_mul,add_mul]
      have q := Nat.mul_le_mul_left i (show (Remain R S (insert z A)).card ≤ V.card by omega)
      omega
    refine ⟨A,by omega,?_⟩
    change (m+i.succ)*V.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,mul_zero]
    exact Nat.zero_le _

theorem small_sample (pos : 0 < m) (high : ∀ e ∈ S, ∑ z, w z < m * Fee R w e) (k : ℕ) :
    ∃ A : Finset X, A.card ≤ k*m ∧ 2^k*(Remain R S A).card ≤ S.card := by
  induction k with
  | zero => exact ⟨∅,by simp,by simp [Remain]⟩
  | succ k ih =>
    obtain ⟨A,c,b⟩ := ih
    obtain ⟨B,d,u⟩ := collect_cuts (R := R) (w := w) (m := m) (S := Remain R S A)
      (fun e j => high e (mem_filter.mp j).1) m
    have eq : Remain R (Remain R S A) B = Remain R S (A ∪ B) := by
      ext e
      simp only [Remain,mem_filter,mem_union]
      grind
    rw [eq,← mul_two,mul_assoc] at u
    refine ⟨A ∪ B,?_,le_trans ?_ b⟩
    · rw [Nat.succ_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add c d)
    rw [pow_succ,mul_assoc]
    exact Nat.mul_le_mul_left _ (le_of_mul_le_mul_left u pos)

end
end SparseFO
