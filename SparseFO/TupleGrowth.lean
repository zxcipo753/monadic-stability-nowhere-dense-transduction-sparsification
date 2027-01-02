module
public import SparseFO.SupportDensity
public import SparseFO.EdgeGrowth

@[expose] public section
open Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X P : Type} {L : ℕ → Type} {k n p r : ℕ} {ε : ℝ}

def DisjointCodes (A B : Finset X) (R : X → (Fin k → X) → Prop) :=
  (∀ y ∈ B, ∃ v, R y v) ∧ (∀ y ∈ B, ∀ v, R y v → ∀ i, v i ∈ A) ∧
    ∀ y ∈ B, ∀ z ∈ B, ∀ v, R y v → R z v → y = z

theorem radix_bound (a c p k m r : ℕ) (hr : 0 < r)
    (bound : a ≤ (p*(6*r))^k*(m*(c*r+1)^k)) :
    a ≤ (p*6*(c+1))^k * m * r^(2*k) := by
  have inc : c*r+1 ≤ (c+1)*r := by rw [Nat.succ_mul]; omega
  calc
    a ≤ _ := bound
    _ ≤ (p*(6*r))^k*(m*((c+1)*r)^k) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left inc _))
    _ = _ := by rw [mul_comm 2 k,pow_mul]; simp only [mul_pow,sq]; ring

theorem finite_code_bound [Finite P] {K : Structures L} (dep : OneCopyDependent K)
    (φ : CodeFormula L P k) (pos : 0 < k) (p : ℕ) :
    ∃ c : ℕ, ∀ (X : Type) [Finite X] (D : StructureOn L X), K X D →
      ∀ (M : P → Finset X) (A B : Finset X), DisjointCodes A B (IsCode D φ M) →
      ∀ r : ℕ, 0 < r → A.card < r^p → B.card ≤ c*A.card*r^(2*k) := by
  obtain ⟨c,low⟩ := support_density dep φ p
  refine ⟨(p*6*(c+1))^k,?_⟩
  intro X inst D mem M A B codes r hr small
  obtain ⟨C,sub,U,f,count,one⟩ := sample_codes hr small _ codes.1 codes.2.1
  have valid (y) (hy : y ∈ C) := ((one y hy _).mpr rfl).1
  have inj : Set.InjOn f C := by
    intro y hy z hz eq
    exact codes.2.2 _ (sub hy) _ (sub hz) (f y) (valid y hy) (eq.symm ▸ valid z hz)
  have deg (s) (hs : s ⊆ A) :=
    low X D mem M U C f one r hr s (lt_of_le_of_lt (card_le_card hs) small)
  have bound := sparse_tuple_count pos deg f inj
    (fun y m => codes.2.1 y (sub m) _ (valid y m))
    (fun y m i j ne => ⟨ne,y,m,i,j,rfl,rfl⟩)
  exact radix_bound _ _ _ _ _ _ hr (count.trans (Nat.mul_le_mul_left _ bound))

theorem choose_radix (hp : 0 < p) (wide : (2*k : ℕ) ≤ (p : ℝ)*ε) (n : ℕ) :
    ∃ r : ℕ, 0 < r ∧ n < r^p ∧ (r : ℝ)^(2*k) ≤ (2 : ℝ)^(2*k)*(1+n : ℝ)^ε := by
  let z := (1+n : ℝ)^((p : ℝ)⁻¹)
  have one : (1 : ℝ) ≤ 1+n := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have nn : (0 : ℝ) ≤ 1+n := zero_le_one.trans one
  have zp : 1 ≤ z := Real.one_le_rpow one (inv_nonneg.mpr (Nat.cast_nonneg _))
  have eq : z^p = 1+n := Real.rpow_inv_natCast_pow nn hp.ne'
  let r := ⌊z⌋₊+1
  have gt : z < (r : ℝ) := by simpa [r] using Nat.lt_floor_add_one z
  have ub : (r : ℝ) ≤ 2*z := by
    rw [two_mul]
    simpa [r] using add_le_add (Nat.floor_le (zero_le_one.trans zp)) zp
  have small : (n : ℝ) < (r : ℝ)^p := calc
    _ < (1+n : ℝ) := lt_add_of_pos_left _ zero_lt_one
    _ = z^p := eq.symm
    _ < _ := pow_lt_pow_left₀ gt (zero_le_one.trans zp) hp.ne'
  have e : (p : ℝ)⁻¹ * ((2*k : ℕ) : ℝ) ≤ ε := by
    rw [← div_eq_inv_mul,div_le_iff₀ (by exact_mod_cast hp : (0 : ℝ) < p),mul_comm ε]
    exact wide
  refine ⟨r,Nat.succ_pos _,by exact_mod_cast small,?_⟩
  calc
    _ ≤ (2*z)^(2*k) := pow_le_pow_left₀ (Nat.cast_nonneg _) ub _
    _ = (2 : ℝ)^(2*k) * (1+n : ℝ)^((p : ℝ)⁻¹ * ((2*k : ℕ) : ℝ)) := by
      rw [mul_pow,Real.rpow_mul_natCast nn]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one e) (by positivity)

/-- All parameters precede the structure and its marks. The finite sets A and B
can overlap, and coordinates of a code can coincide. -/
theorem counting_by_tuple_codes [Finite P] {K : Structures L} (dep : OneCopyDependent K)
    (φ : CodeFormula L P k) (pos : 0 < k) (eps : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : Type) [Finite X] (D : StructureOn L X), K X D →
      ∀ (M : P → Finset X) (A B : Finset X), DisjointCodes A B (IsCode D φ M) →
        (B.card : ℝ) ≤ C*(1+A.card : ℝ)^(1+ε) := by
  obtain ⟨p,hp⟩ := exists_nat_gt (((2*k : ℕ) : ℝ)/ε)
  have pr : (0 : ℝ) < p := lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) eps.le) hp
  have pp : 0 < p := by exact_mod_cast pr
  have wide := ((div_lt_iff₀ eps).mp hp).le
  obtain ⟨c,bound⟩ := finite_code_bound dep φ pos p
  refine ⟨(c : ℝ)*2^(2*k),by positivity,?_⟩
  intro X inst D mem M A B codes
  obtain ⟨r,hr,small,ub⟩ := choose_radix pp wide A.card
  have nn : 0 < (1+A.card : ℝ) := by positivity
  calc
    _ ≤ (c : ℝ)*A.card*(r : ℝ)^(2*k) := by exact_mod_cast bound X D mem M A B codes r hr small
    _ ≤ (c : ℝ)*(1+A.card)*(2^(2*k)*(1+A.card : ℝ)^ε) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
        (Nat.cast_nonneg _)) ub (by positivity) (by positivity)
    _ = _ := by rw [Real.rpow_add nn,Real.rpow_one]; ring

end
end SparseFO
