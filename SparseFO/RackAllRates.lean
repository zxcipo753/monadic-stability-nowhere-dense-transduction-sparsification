module
public import SparseFO.RackDecisionPrice

@[expose] public section
open Function Finset
namespace SparseFO

def densePrice (a C : ℕ) := C*(3^a)^3

theorem dense_price {a n l C t : ℕ} (d : ℕ) (ha : 0 < a) (len : n^a ≤ l)
    (cost : (t:ℝ) ≤ C*((n:ℝ)+2)^((a:ℝ)+1+tolerance d)) :
    (t:ℝ) ≤ densePrice a C * ((l:ℝ)+2)^(1+1/(a:ℝ)+tolerance d) := by
  have b : (1:ℝ) ≤ a := by exact_mod_cast ha
  obtain ⟨pos,small⟩ := tolerance_range d
  have bound := cost.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) (add_le_add_right
      (le_mul_of_one_le_left pos.le b) ((a:ℝ)+1))) (Nat.cast_nonneg _))
  apply (dense_conversion ha len pos (Nat.cast_nonneg _) bound).trans
  rw [densePrice,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_natCast ((3:ℝ)^a) 3]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
    (by push_cast; linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) b])

variable {L : ℕ → Type} [ShelfKeys L] {K : Structures L} {k m : ℕ}
    (a : Fits L (k+1)) {p : Bare L Empty} (w : Wiring p) (h : WiredBounds L) (d : ℕ)

theorem stamped_output {D : InputFamily L m} (mem : Nonempty (Fin m) → NumericalTheory h _ (inputFamily D))
    {r : RackOutput a m} (st : Represents a D r) :
    (r.2.size:ℝ)+EdgeNumber (r.2.graph.binary ()) univ ≤ outputRate a h d*((m:ℝ)+2)^(1+tolerance d) := by
  let l := nextPrecision 1 d
  let z := 2^densityRounds l
  have ban := ban_number a h z mem st
  have s := (rack_graph (K := fun X D => Nonempty X → NumericalTheory h X D) mem st).2
  have t := density_price l s ban univ
  rw [card_univ,Fintype.card_fin] at t
  have v := (show (r.2.size:ℝ)+1 ≤ r.2.size+3 by linarith).trans (stamp_rate a h l mem st)
  have q := rate_sub (k := 1) (D := densityPrice l (banNumber a h z))
    (y := (r.2.size:ℝ)+EdgeNumber (r.2.graph.binary ()) univ) d le_rfl
    (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity) v (by rw [Nat.cast_one]; exact t)
  rw [Nat.cast_one] at q
  exact q

def allRates := programRate k L a h d + outputRate a h d +
  densePrice (k+2) (programRate k L a h d) + evaluationPrice a w h d

variable [PagePlan]

theorem all_rates (fin : ∀ X D, K X D → Finite X) (ok : Controls K h)
    (D : InputFamily L m) (mem : K _ (inputFamily D)) :
    RackPrices a w (tolerance d) (allRates a w h d) ⟨m,D⟩ := by
  have widen {A : ℕ} (le : A ≤ allRates a w h d) {x y : ℝ} (u : y ≤ A*x) (pos : 0 ≤ x) :
      y ≤ allRates a w h d*x := u.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) pos)
  constructor
  · intro r t run
    have c := program_time a h d fin ok D mem run
    have s := stamped_output a h d (numerical_memory _ ok mem) (rack_sound a run)
    refine ⟨widen (by unfold allRates; omega) c (by positivity),
      widen (by unfold allRates; omega) s (by positivity),?_⟩
    intro l len
    rw [show (k:ℝ)+3 = (↑(k+2):ℝ)+1 by push_cast; ring] at c
    have b := dense_price d (by omega : 0 < k+2) len c
    rw [Nat.cast_add k 2,Nat.cast_ofNat] at b
    exact widen (by unfold allRates; omega) b (by positivity)
  intro x t run
  exact widen (by unfold allRates; omega) (evaluation_price a w h d fin ok D mem run) (by positivity)

end SparseFO
