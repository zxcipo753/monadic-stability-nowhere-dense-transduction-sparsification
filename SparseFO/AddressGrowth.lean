module
public import SparseFO.AddressVisits

@[expose] public section
open Function Finset
namespace SparseFO

theorem address_square {j m v e q : ℕ} {C δ : ℝ} (p : 0 < δ)
    (b : q ≤ j*(m+v+e+1)^2) (g : (v:ℝ)+e ≤ C*((m:ℝ)+2)^(1+δ)) :
    (q:ℝ) ≤ j*(C+1)^2*((m:ℝ)+2)^(2+(δ+δ)) := by
  have h : (m:ℝ)+1 ≤ ((m:ℝ)+2)^(1+δ) :=
    (show (m:ℝ)+1 ≤ m+2 by linarith).trans (Real.self_le_rpow_of_one_le
      (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by linarith))
  have u : (m:ℝ)+v+e+1 ≤ (C+1)*((m:ℝ)+2)^(1+δ) := by
    rw [add_mul,one_mul]
    linarith
  have r : (q:ℝ) ≤ j*((m:ℝ)+v+e+1)^2 := by exact_mod_cast b
  apply r.trans
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) u 2)
    (Nat.cast_nonneg j)).trans
  rw [mul_pow,← mul_assoc,show (2:ℝ)+(δ+δ) = (1+δ)+(1+δ) by ring,
    Real.rpow_add (by positivity) (1+δ) (1+δ),pow_two (((m:ℝ)+2)^(1+δ:ℝ))]

variable {L : ℕ → Type} [Fintype (SymbolSet L)]
    [Encodable (Σ n, L n)] [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    (c : SymbolIndex L) {w : ℕ} (a : Fits L w) {K : Structures L}

theorem address_growth (fin : ∀ X D, K X D → Finite X) (low : HalfStable K)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m (x : Fin m) (R : InputFamily L m), K _ (inputFamily R) →
      let i := codeIndex c a x (sendInput R)
      let G := UniversalSchedule a i
      let s := loadInput c x (sendInput R)
      ∀ q B, Responds (tapeModel c s x) (rowQuestions G) q B →
        (addressVisits G x q:ℝ) ≤ C*((m:ℝ)+2)^(2+ε) := by
  obtain ⟨g,sub⟩ := stable_envelope (half_to_bounds fin low)
  let k := Cutoff c g a
  let f := fun i => 4+2*Fintype.card (UniversalSchedule a i).labels
  let j := ∑ i ∈ range (k+1), f i
  obtain ⟨D,_,h⟩ := streamed_growth c a fin low (half_pos pos)
  refine ⟨j*(D+1)^2,by positivity,?_⟩
  intro m x R mem i G s q B t
  have le : i ≤ k := (code_index c a x R).2 k
    (cutoff_valid c g a _ _ (sub _ _ ⟨x⟩ mem))
  have wid : f i ≤ j :=
    single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le le))
  have u := h m x R mem univ
  rw [card_univ] at u
  have v := address_square (half_pos pos) ((address_visits G c s x q t).trans
    (Nat.mul_le_mul_right _ wid)) u
  rwa [add_halves] at v

end SparseFO
