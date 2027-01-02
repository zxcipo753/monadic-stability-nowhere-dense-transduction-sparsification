module
public import SparseFO.RackWords

@[expose] public section
open Function Finset
namespace SparseFO

theorem charge_rate (q k d C m t : ℕ) {x b : ℝ}
    (base : (m:ℝ)+1 ≤ x) (one : 1 ≤ b) (top : b ≤ (k:ℝ)+3)
    (h : (t:ℝ) ≤ C*x^(b+tolerance (nextPrecision (k+3) d))) :
    (wordVisits q m t:ℝ) ≤ wordCoefficient q (nextPrecision (k+3) d) C * x^(b+tolerance d) := by
  apply (charge_words q base one h).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le ((show (1:ℝ) ≤ m+1 by simp).trans base)
  rw [next_precision]
  exact (inner_slack (show 1 ≤ (↑(k+3:ℕ):ℝ) by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
    (tolerance_range d).1).2 b one (by push_cast; exact top)

theorem any_rate {ε : ℝ} (pos : 0 < ε) : ∃ d, tolerance d ≤ ε := by
  obtain ⟨d,h⟩ := exists_nat_gt (1 / ε)
  refine ⟨d,?_⟩
  rw [div_lt_iff₀ pos] at h
  rw [tolerance,div_le_iff₀ (by positivity)]
  nlinarith

variable {L : ℕ → Type} [ShelfKeys L] {k m : ℕ} (a : Fits L (k+1))
    {p : Bare L Empty} (w : Wiring p)

/-- The same advice-free encoder for every value of slack and every
choice of the multiplicative address cost. -/
def encodeInput (D : InputFamily L m) := produceRack a _ (deck_aligned _) D

def decideInput (D : InputFamily L m) := evaluateRack a _ (deck_aligned _) w D

variable [PagePlan]

def Rated (q : ℕ) (ε : ℝ) (C : ℕ) (D : InputFamily L m) :=
  let v := (C:ℝ)*((m:ℝ)+2)^((k:ℝ)+3+ε)
  (∃ t, rackProgram k L a m D (encodeInput a D) t ∧
    (wordVisits q m t:ℝ) ≤ v ∧ ∀ l : ℕ, m^(k+2) ≤ l →
      (wordVisits q m t:ℝ) ≤ C*((l:ℝ)+2)^(1+1/((k:ℝ)+2)+ε)) ∧
  ∃ t, EvaluationRun a w D (decideInput a w D) t ∧ (wordVisits q m t:ℝ) ≤ v

theorem rated_input (q d C : ℕ) {ε : ℝ} (slack : tolerance d ≤ ε)
    {D : InputFamily L m} (h : RackPrices a w (tolerance (nextPrecision (k+3) d)) C ⟨m,D⟩) :
    Rated a w q ε (wordCoefficient q (nextPrecision (k+3) d) C) D := by
  have u {t : ℕ} {x b : ℝ} (base : (m:ℝ)+1 ≤ x) (one : 1 ≤ b) (top : b ≤ (k:ℝ)+3)
      (cost : (t:ℝ) ≤ C*x^(b+tolerance (nextPrecision (k+3) d))) :=
    (charge_rate q k d C m t base one top cost).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        ((show (1:ℝ) ≤ m+1 by simp).trans base) (add_le_add_right slack b)) (by positivity))
  have big : (1:ℝ) ≤ (k:ℝ)+3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have base : (m:ℝ)+1 ≤ m+2 := by linarith
  obtain ⟨t,r⟩ := produce_run a _ (deck_aligned _) D
  obtain ⟨s,v⟩ := evaluation_run a _ (deck_aligned _) w D
  obtain ⟨c,_,f⟩ := h.1 _ _ r
  refine ⟨⟨t,r,u base big le_rfl c,?_⟩,s,v,u base big le_rfl (h.2 _ _ v)⟩
  intro l len
  have ml : m ≤ l := (Nat.le_self_pow (by omega : k+2 ≠ 0) m).trans len
  have x : (1:ℝ) / (k+2) ≤ 1 := (div_le_one (by positivity)).mpr
    (by linarith [Nat.cast_nonneg (α := ℝ) k])
  exact u (by linarith [Nat.cast_le (α := ℝ) |>.mpr ml])
    (by have : (0:ℝ) < 1/(k+2) := by positivity
        linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k]) (f l len)

end SparseFO
