module
public import SparseFO.RackNumericInput

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} [ShelfKeys L] {K : Structures L} {k m : ℕ}
    (b : ℕ → ℕ) (a : Fits L (k+1))

def encoderConstant (q d : ℕ) :=
  let j := nextPrecision (k+3) d
  let C := programRate k L a (numericPrices L b) j
  wordCoefficient q j (C + densePrice (k+2) C)

variable [PagePlan]

theorem effective_time (fin : ∀ X D, K X D → Finite X) (valid : ValidLadders K b)
    (D : InputFamily L m) (mem : K _ (inputFamily D)) (q d : ℕ)
    {ε : ℝ} (slack : tolerance d ≤ ε) :
    ∃ t, rackProgram k L a m D (encodeInput a D) t ∧
      (wordVisits q m t:ℝ) ≤ encoderConstant b a q d*((m:ℝ)+2)^((k:ℝ)+3+ε) ∧
      ∀ l : ℕ, m^(k+2) ≤ l →
        (wordVisits q m t:ℝ) ≤ encoderConstant b a q d*((l:ℝ)+2)^(1+1/((k:ℝ)+2)+ε) := by
  let j := nextPrecision (k+3) d
  let C := programRate k L a (numericPrices L b) j
  let B := C + densePrice (k+2) C
  obtain ⟨t,r⟩ := produce_run a _ (deck_aligned _) D
  have u {x z : ℝ} (base : (m:ℝ)+1 ≤ x) (one : 1 ≤ z) (top : z ≤ (k:ℝ)+3)
      {A : ℕ} (le : A ≤ B) (cost : (t:ℝ) ≤ A*x^(z+tolerance j)) :
      (wordVisits q m t:ℝ) ≤ encoderConstant b a q d*x^(z+ε) :=
    (charge_rate q k d B m t base one top (cost.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (Real.rpow_nonneg
        (by linarith [Nat.cast_nonneg (α := ℝ) m]) _)))).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        ((show (1:ℝ) ≤ m+1 by simp).trans base) (add_le_add_right slack z)) (by positivity))
  have c := program_time a _ j fin (numeric_prices b valid) D mem r
  refine ⟨t,r,u (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k]) le_rfl
    (Nat.le_add_right C _) c,?_⟩
  intro l len
  have ml : m ≤ l := (Nat.le_self_pow (by omega : k+2 ≠ 0) m).trans len
  have x : (1:ℝ) / (k+2) ≤ 1 := (div_le_one (by positivity)).mpr
    (by linarith [Nat.cast_nonneg (α := ℝ) k])
  rw [show (k:ℝ)+3 = (↑(k+2):ℝ)+1 by push_cast; ring] at c
  have t' := dense_price j (by omega : 0 < k+2) len c
  rw [Nat.cast_add k 2,Nat.cast_ofNat] at t'
  exact u (by linarith [Nat.cast_le (α := ℝ) |>.mpr ml])
    (by have : (0:ℝ) < 1/(k+2) := by positivity
        linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k]) (Nat.le_add_left _ C) t'

theorem effective_decision (fin : ∀ X D, K X D → Finite X) (valid : ValidLadders K b)
    (D : InputFamily L m) (mem : K _ (inputFamily D)) (q d : ℕ)
    {ε : ℝ} (slack : tolerance d ≤ ε) {p : Bare L Empty} (w : Wiring p) :
    Rated a w q ε (timeConstant b a w q d) D ∧
    (decideInput a w D = true ↔ Interp (inputFamily D) p Empty.elim) :=
  ⟨rated_input a w q d _ slack (all_rates a w _ _ fin (numeric_prices b valid) D mem),
    decide_input a w D⟩

end SparseFO
