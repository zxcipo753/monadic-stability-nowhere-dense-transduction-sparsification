module
public import SparseFO.IntervalGrowth

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (L 0)] [Fintype (SymbolSet L)]
    [Encodable (Σ n, L n)] [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    (c : SymbolIndex L) {w : ℕ} (a : Fits L w) {K : Structures L}

def prefixQueries {m : ℕ} (x : Fin m) (R : InputFamily L m) :=
  let i := codeIndex c a x (sendInput R)
  queryCount (UniversalSchedule a i) c (loadInput c x (sendInput R)) x i

theorem interval_schedule (fin : ∀ X D, K X D → Finite X) (low : HalfStable K)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m (x : Fin m) (R : InputFamily L m), K _ (inputFamily R) →
      (prefixQueries c a x R : ℝ) ≤ C*((m:ℝ)+2)^(1+ε) := by
  obtain ⟨g,sub⟩ := stable_envelope (half_to_bounds fin low)
  let k := Cutoff c g a
  let f := fun i => queryWidth (UniversalSchedule a i) i
  let j := ∑ i ∈ range (k+1), f i
  have p : 0 < ε/2 := half_pos pos
  obtain ⟨D,d,h⟩ := streamed_growth c a fin low p
  have two : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have z : 0 < D := by linarith
  refine ⟨j*(1/((ε/2)*Real.log 2)+1)*(D+1),by positivity,?_⟩
  intro m x R mem
  let i := codeIndex c a x (sendInput R)
  let G := UniversalSchedule a i
  let t := loadInput c x (sendInput R)
  have le : i ≤ k := (code_index c a x R).2 k
    (cutoff_valid c g a _ _ (sub _ _ ⟨x⟩ mem))
  have wid : f i ≤ j :=
    single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le le))
  have cost := (width_bound G c t x i).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ wid))
  have u := h m x R mem univ
  rw [card_univ] at u
  have r := query_growth p cost u
  rw [add_halves] at r
  exact r

end SparseFO
