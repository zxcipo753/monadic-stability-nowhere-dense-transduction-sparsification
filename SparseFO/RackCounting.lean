module
public import SparseFO.RackMarked

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} {K : Structures L} {P X : Type} [Fintype P] [Encodable P] {k : ℕ}
    (b : WiredBounds L) {f : CodeFormula L P k} (w : Wiring f)

def routeQuota (p : ℕ) :=
  2*(b _ _ (wireSymTravel (wireEdgeCode w) (2^p))+1)+1

def supportPrice (p : ℕ) := DensityCost (routeQuota b w p) p

def tuplePrice (d : ℕ) :=
  let p := 2*k*(d+1)
  (p*6*(supportPrice b w p+1))^k * 2^(2*k)

theorem support_price (ok : Controls K b) (p : ℕ) [Finite X] (D : StructureOn L X) (mem : K X D)
    (M : P → Finset X) (U : Fin k → Finset X) (C : Finset X) (v : X → Fin k → X)
    (one : SoleCode (IsCode D f M) U C v) (r : ℕ) (hr : 0 < r)
    (s : Finset X) (small : s.card < r^p) :
    IncCount (Cooccurs C v) s s ≤ supportPrice b w p*r*s.card := by
  obtain ⟨G,simple,no⟩ := half_obstruction b ok (wireSymTravel (wireEdgeCode w) (2^p))
  by_contra! big
  obtain ⟨_,_,le,⟨R⟩⟩ := dyadic_subdivision (Nat.succ_pos _) hr (cooccurs_simple C v) small big
  exact no (output_from_routes mem f M one R le G simple (Nat.le_succ _))

theorem radix_price (ok : Controls K b) (p : ℕ) (pos : 0 < k)
    [Finite X] (D : StructureOn L X) (mem : K X D)
    (M : P → Finset X) (A B : Finset X) (codes : DisjointCodes A B (IsCode D f M))
    (r : ℕ) (hr : 0 < r) (small : A.card < r^p) :
    B.card ≤ (p*6*(supportPrice b w p+1))^k * A.card * r^(2*k) := by
  classical
  obtain ⟨C,sub,U,v,count,one⟩ := sample_codes hr small _ codes.1 codes.2.1
  have valid (y) (hy : y ∈ C) := ((one y hy _).mpr rfl).1
  have inj : Set.InjOn v C := by
    intro y hy z hz eq
    exact codes.2.2 _ (sub hy) _ (sub hz) (v y) (valid y hy) (eq.symm ▸ valid z hz)
  have deg (s) (hs : s ⊆ A) :=
    support_price b w ok p D mem M U C v one r hr s (lt_of_le_of_lt (card_le_card hs) small)
  have bound := sparse_tuple_count pos deg v inj
    (fun y m => codes.2.1 y (sub m) _ (valid y m))
    (fun y m i j ne => ⟨ne,y,m,i,j,rfl,rfl⟩)
  exact radix_bound _ _ _ _ _ _ hr (count.trans (Nat.mul_le_mul_left _ bound))

theorem tuple_price (ok : Controls K b) (d : ℕ) (pos : 0 < k)
    [Finite X] (D : StructureOn L X) (mem : K X D)
    (M : P → Finset X) (A B : Finset X) (codes : DisjointCodes A B (IsCode D f M)) :
    (B.card : ℝ) ≤ tuplePrice b w d*(1+A.card : ℝ)^(1+tolerance d) := by
  let p := 2*k*(d+1)
  let c := (p*6*(supportPrice b w p+1))^k
  have wide : (↑(2*k:ℕ):ℝ) ≤ (p:ℝ)*tolerance d := by
    unfold p tolerance
    push_cast
    apply le_of_eq
    field_simp
  obtain ⟨r,hr,small,ub⟩ := choose_radix (show 0 < p by unfold p; positivity) wide A.card
  have nn : 0 < (1 + A.card : ℝ) := by positivity
  change _ ≤ (↑(c*2^(2*k):ℕ):ℝ)*_
  calc
    _ ≤ (c:ℝ)*A.card*(r:ℝ)^(2*k) := by
      exact_mod_cast radix_price b w ok p pos D mem M A B codes r hr small
    _ ≤ (c:ℝ)*(1+A.card)*(2^(2*k)*(1+A.card : ℝ)^(tolerance d)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
        (Nat.cast_nonneg _)) ub (by positivity) (by positivity)
    _ = _ := by rw [Real.rpow_add nn,Real.rpow_one]; push_cast; ring

end SparseFO
