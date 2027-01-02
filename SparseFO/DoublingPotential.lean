module
public import SparseFO.GreedyLists

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

theorem fee_power (u D : ℕ) : (u+D)*u^D ≤ u*(u+1)^D := by
  induction D with
  | zero => simp
  | succ D ih =>
    have a : (u+D.succ)*u ≤ (u+D)*(u+1) := by nlinarith
    rw [pow_succ,pow_succ]
    calc
      _ = (u+D.succ)*u*u^D := by rw [Nat.succ_eq_add_one]; ring
      _ ≤ (u+D)*(u+1)*u^D := Nat.mul_le_mul_right _ a
      _ = (u+D)*u^D*(u+1) := by ring
      _ ≤ u*(u+1)^D*(u+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

variable {X : Type} [Fintype X] {R : X → X → Prop} {U : Finset X} {w : X → ℕ}
  {c k : ℕ} {l : List X}

theorem potential_drop (trace : TraceSlope R c) (pc : 0 < c) (few : U.card^2 < 2^k)
    {e : X × X} (hm : e ∈ U.offDiag) (best : ∀ v ∈ U.offDiag, Fee R w e ≤ Fee R w v) :
    (∑ z, DoubleWeight R w e z) * ((U.erase e.1).card+1)^FeeFactor c k ≤
      (∑ z, w z)*(U.card+1)^FeeFactor c k := by
  have a := (mem_offDiag.mp hm).1
  have p := card_pos.mpr ⟨_,a⟩
  rw [card_erase_add_one a]
  have h := cheap_minimum trace pc few best
  have eq : ∑ z, DoubleWeight R w e z = (∑ z, w z) + Fee R w e := sum_add_distrib
  rw [eq]
  let d := FeeFactor c k
  let W := ∑ z, w z
  have b : U.card * (W + Fee R w e) ≤ (U.card+d)*W := by
    rw [mul_add,add_mul]
    exact Nat.add_le_add_left h _
  apply le_of_mul_le_mul_left _ p
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_right _ b).trans ?_
  calc
    _ = W*((U.card+d)*U.card^d) := by ring
    _ ≤ W*(U.card*(U.card+1)^d) := Nat.mul_le_mul_left _ (fee_power _ _)
    _ = U.card*(W*(U.card+1)^d) := by ring

theorem greedy_potential (trace : TraceSlope R c) (pc : 0 < c) (few : U.card^2 < 2^k)
    (h : GreedyList R U w l) (z : X) :
    w z * 2^Starts (fun x => R x z) False l ≤ 2*((∑ i, w i)*(U.card+1)^FeeFactor c k) := by
  induction h with
  | stop U w h =>
    have bound (l : List X) (p : Prop) : Starts (fun x => R x z) p l ≤ l.length := by
      induction l generalizing p with
      | nil => simp [Starts]
      | cons a l ih =>
        rw [Starts,List.length_cons]
        have q := ih (R a z)
        split <;> omega
    have d := bound U.toList False
    rw [length_toList] at d
    have t := Nat.pow_le_pow_right (by decide : 0 < 2) (d.trans h)
    rw [pow_one] at t
    have s : w z ≤ ∑ i, w i := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ _)
    have v : 1 ≤ (U.card+1)^FeeFactor c k := Nat.one_le_pow _ _ (by omega)
    rw [mul_comm (w z)]
    exact Nat.mul_le_mul t (s.trans (Nat.le_mul_of_pos_right _ v))
  | @next U w e hm best l _ ih =>
    have b := card_le_card (erase_subset e.1 U)
    have smaller := ih (lt_of_le_of_lt (Nat.pow_le_pow_left b 2) few)
    have j := smaller.trans (Nat.mul_le_mul_left 2 (potential_drop trace pc few hm best))
    refine le_trans ?_ j
    let q := fun x => R x z
    have u := insertion_cost q False e.1 e.2 l
    apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) u))
    rw [pow_add]
    unfold DoubleWeight Disagrees
    dsimp only [q]
    split_ifs <;> simp
    nlinarith

end
end SparseFO
