module
public import SparseFO.Rank
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Lattice.Union
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
open Finset
open scoped Classical
namespace SparseFO

variable {k L : ℕ}

def Vote (f : Fin k → Prop) : Prop := k < 2 * (univ.filter f).card
noncomputable def Errors (f : Fin k → Prop) (v : Prop) :=
  univ.filter fun i => f i ≠ v
def Regular (L : ℕ) (f : Fin k → Prop) := (Errors f (Vote f)).card ≤ L

theorem majority_side (f : Fin k → Prop) :
    k ≤ 2 * (univ.filter (fun i => f i = Vote f)).card := by
  have e := card_filter_add_card_filter_not (s := univ) f
  rw [card_univ,Fintype.card_fin] at e
  by_cases t : Vote f
  · simp only [eq_true t,eq_iff_iff,iff_true]
    exact (show k < 2 * (univ.filter f).card from t).le
  · have u : ¬ k < 2 * (univ.filter f).card := t
    simp only [eq_false t,eq_iff_iff,iff_false]
    omega

theorem rectangle (D : Fin k → Fin k → Prop)
    (rows : ∀ i, Regular L (D i)) (cols : ∀ j, Regular L (fun i => D i j)) (b : Prop) :
    let s := Errors (fun i => Vote (D i)) b
    let t := univ.filter (fun j => Vote (fun i => D i j) = b)
    s.card * t.card ≤ s.card * L + t.card * L := by
  intro s t
  let r := fun i j => if D i j ≠ Vote (D i) then 1 else 0
  let c := fun j i => if D i j ≠ Vote (fun a => D a j) then 1 else 0
  have count (u : Finset (Fin k)) (f : Fin k → Prop) (hf : Regular L f) :
      (∑ i ∈ u, if f i ≠ Vote f then 1 else 0) ≤ L := by
    rw [sum_boole,Nat.cast_id]
    exact (card_le_card (filter_subset_filter _ (subset_univ u))).trans hf
  have bound (i) (hi : i ∈ s) (j) (hj : j ∈ t) : 1 ≤ r i j + c j i := by
    have ne : Vote (D i) ≠ b := (mem_filter.mp hi).2
    have e : Vote (fun a => D a j) = b := (mem_filter.mp hj).2
    unfold r c
    split
    · omega
    split
    · omega
    · rename_i g h
      exact False.elim (ne ((not_not.mp g).symm.trans ((not_not.mp h).trans e)))
  calc
    _ = ∑ _i ∈ s, ∑ _j ∈ t, 1 := by simp
    _ ≤ ∑ i ∈ s, ∑ j ∈ t, (r i j + c j i) :=
      sum_le_sum fun i hi => sum_le_sum fun j hj => bound i hi j hj
    _ = (∑ i ∈ s, ∑ j ∈ t, r i j) + ∑ j ∈ t, ∑ i ∈ s, c j i := by
      simp_rw [sum_add_distrib]
      rw [sum_comm (s := s) (t := t) (f := fun i j => c j i)]
    _ ≤ (∑ _i ∈ s, L) + ∑ _j ∈ t, L :=
      Nat.add_le_add (sum_le_sum fun i _ => count _ _ (rows i))
        (sum_le_sum fun j _ => count _ _ (cols j))
    _ = _ := by simp

theorem minority_bound {a b : ℕ} (big : 2 * (L^2 + L) < k)
    (half : k ≤ 2*b) (rect : a*b ≤ a*L+b*L) : a ≤ L := by
  by_contra! h
  have gap : L^2 + L < b := by omega
  have step : a * (b - L) ≥ (L+1) * (b-L) := Nat.mul_le_mul_right _ h
  rw [Nat.mul_sub,Nat.mul_sub] at step
  have h1 : a*L ≤ a*b := Nat.mul_le_mul_left _ (by omega)
  have h2 : (L+1)*L ≤ (L+1)*b := Nat.mul_le_mul_left _ (by omega)
  have e : (L+1)*b = b*L + b := by rw [Nat.add_mul,one_mul,mul_comm]
  have f : (L+1)*L = L^2 + L := by rw [Nat.add_mul,one_mul,pow_two]
  omega

theorem majority_grid (big : 2 * (L^2 + L) < k) (D : Fin k → Fin k → Prop)
    (rows : ∀ i, Regular L (D i)) (cols : ∀ j, Regular L (fun i => D i j)) :
    Regular L (fun i => Vote (D i)) ∧
      Vote (fun i => Vote (D i)) = Vote (fun j => Vote (fun i => D i j)) := by
  let f := fun i => Vote (D i)
  let g := fun j => Vote (fun i => D i j)
  have few : (Errors f (Vote g)).card ≤ L :=
    minority_bound big (majority_side g) (rectangle D rows cols (Vote g))
  have same : Vote f = Vote g := by
    by_contra ne
    have sub : (univ.filter (fun i => f i = Vote f)) ⊆ Errors f (Vote g) := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,fun e => ne ((mem_filter.mp hi).2.symm.trans e)⟩
    have := (card_le_card sub).trans few
    have hh := majority_side f
    omega
  exact ⟨show (Errors f (Vote f)).card ≤ L by rw [same]; exact few,same⟩

end SparseFO
