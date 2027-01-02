module
public import SparseFO.Subdivide
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
open Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X : Type} {E : X → X → Prop} {s : Finset X} {η : ℝ} {p t n : ℕ}

def EdgeNumber (E : X → X → Prop) (s : Finset X) := IncCount E s s / 2

theorem edge_orientation (simple : Simple E) (f : X → ℕ) (inj : Set.InjOn f s) :
    IncCount E s s = 2*((s ×ˢ s).filter fun e => E e.1 e.2 ∧ f e.1 < f e.2).card := by
  let w := (s ×ˢ s).filter fun e => E e.1 e.2
  let a := fun e : X × X => f e.1 < f e.2
  have eq : (w.filter fun e => ¬ a e).card = (w.filter a).card := by
    apply card_bij (fun e _ => e.swap)
    · rintro ⟨x,y⟩ he
      obtain ⟨h,notlt⟩ := mem_filter.mp he
      obtain ⟨m,edge⟩ := mem_filter.mp h
      obtain ⟨hx,hy⟩ := mem_product.mp m
      have ne : f x ≠ f y := by
        intro q
        have eq : x = y := inj hx hy q
        subst x
        exact simple.1 _ edge
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,simple.2 _ _ edge⟩,
        lt_of_le_of_ne (le_of_not_gt notlt) ne.symm⟩
    · exact fun _ _ _ _ e => Prod.swap_injective e
    rintro ⟨x,y⟩ hy
    obtain ⟨mem,lt⟩ := mem_filter.mp hy
    obtain ⟨m,edge⟩ := mem_filter.mp mem
    obtain ⟨hx,hy⟩ := mem_product.mp m
    exact ⟨(y,x),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,
      simple.2 _ _ edge⟩,not_lt_of_ge lt.le⟩,rfl⟩
  have total := card_filter_add_card_filter_not (s := w) a
  rw [eq,← two_mul] at total
  rw [← incidence_product]
  unfold w at total
  rw [filter_filter] at total
  exact total.symm

theorem density_exponent (positive : 0 < η) : ∃ p : ℕ, 0 < p ∧ 2 ≤ (p : ℝ)*η := by
  obtain ⟨p,hp⟩ := exists_nat_gt (2/η)
  have pos : (0 : ℝ) < p := lt_trans (div_pos (by norm_num) positive) hp
  exact ⟨p,by exact_mod_cast pos,((div_lt_iff₀ positive).mp hp).le⟩

theorem root_threshold (positive : 0 < η) (hp : 0 < p) (wide : 2 ≤ (p : ℝ)*η)
    (c : ℕ) (large : (2*c+2)^p ≤ n) :
    ∃ a : ℕ, 0 < a ∧ n < a^p ∧ (↑(c*a*n) : ℝ) < (n : ℝ)^(1+η) := by
  let z := (n : ℝ)^((p : ℝ)⁻¹)
  have nn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have zp : 0 ≤ z := Real.rpow_nonneg nn _
  have eq : z^p = n := Real.rpow_inv_natCast_pow nn hp.ne'
  let b := ⌊z⌋₊
  have lo : (b : ℝ)^p ≤ n := eq ▸ pow_le_pow_left₀ (Nat.cast_nonneg b) (Nat.floor_le zp) p
  have hi : (n : ℝ) < ((↑(b+1 : ℕ) : ℝ))^p := by
    rw [← eq,Nat.cast_add,Nat.cast_one]
    exact pow_lt_pow_left₀ (Nat.lt_floor_add_one z) zp hp.ne'
  have ub : n < (b+1)^p := by exact_mod_cast hi
  have lb : b^p ≤ n := by exact_mod_cast lo
  have hbc : 2*c+2 ≤ b := by
    by_contra! bad
    exact (not_lt_of_ge ((Nat.pow_le_pow_left bad p).trans large)) ub
  have small : c*(b+1) < b^2 := by
    calc
      c*(b+1) ≤ c*(2*b) := Nat.mul_le_mul_left _ (by omega)
      _ = (2*c)*b := by ring
      _ < b*b := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ = _ := (sq b).symm
  have one : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have lower : (↑(c*(b+1)) : ℝ) < (n : ℝ)^η := by
    calc
      _ < (b : ℝ)^2 := by exact_mod_cast small
      _ = (b : ℝ)^(2 : ℝ) := (Real.rpow_two _).symm
      _ ≤ (b : ℝ)^((p : ℝ)*η) := Real.rpow_le_rpow_of_exponent_le one wide
      _ = ((b : ℝ)^p)^η := Real.rpow_natCast_mul (Nat.cast_nonneg _) _ _
      _ ≤ _ := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg _) _) lo positive.le
  have np : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by omega)) lb
  have nr : (0 : ℝ) < n := by exact_mod_cast np
  refine ⟨b+1,Nat.succ_pos _,ub,?_⟩
  rw [Real.rpow_add nr,Real.rpow_one,Nat.cast_mul,mul_comm (n : ℝ)]
  exact mul_lt_mul_of_pos_right lower nr

/-- The length cutoff precedes the choice of clique order. -/
theorem density_subdivision (positive : 0 < η) :
    ∃ L : ℕ, ∀ t : ℕ, 3 ≤ t → ∃ N : ℕ, ∀ (X : Type) (E : X → X → Prop) (s : Finset X),
      Simple E → N ≤ s.card → (s.card : ℝ)^(1+η) ≤ (EdgeNumber E s : ℝ) →
      ∃ h, 1 ≤ h ∧ h ≤ L ∧ Nonempty (Routes E s t h) := by
  obtain ⟨p,hp,wide⟩ := density_exponent positive
  refine ⟨2^p,fun t ht => ⟨(2*DensityCost t p+2)^p,?_⟩⟩
  intro X E s simple large dense
  obtain ⟨a,ha,size,sm⟩ := root_threshold positive hp wide _ large
  have strict : DensityCost t p*a*s.card < EdgeNumber E s := by
    exact_mod_cast lt_of_lt_of_le sm dense
  exact dyadic_subdivision (by omega) ha simple size (lt_of_lt_of_le strict (Nat.div_le_self _ _))

theorem almost_linear_edges {K : ∀ X : Type, (X → X → Prop) → Prop}
    (nd : NowhereDense K) (positive : 0 < η) :
    ∃ N : ℕ, ∀ (X : Type) (E : X → X → Prop) (s : Finset X),
      K X E → Simple E → N ≤ s.card → (EdgeNumber E s : ℝ) < (s.card : ℝ)^(1+η) := by
  obtain ⟨L,force⟩ := density_subdivision positive
  obtain ⟨m,ban⟩ := nd L
  obtain ⟨N,go⟩ := force (m+3) (by omega)
  refine ⟨N,fun X E s mem simple large => lt_of_not_ge fun dense => ?_⟩
  obtain ⟨_,_,le,⟨R⟩⟩ := go X E s simple large dense
  exact ban X E mem (routes_minor R simple le (by omega))

end
end SparseFO
