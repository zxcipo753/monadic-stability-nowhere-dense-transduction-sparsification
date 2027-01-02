module
public import SparseFO.PulseWords

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] {m w : ℕ}
    [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    (c : SymbolIndex L) (a : Fits L w) (x : Fin m)

def checkCodeAt (i : ℕ) :=
  bitCode (formulaGate c x (installed (trialOps (UniversalSchedule a i) c)) [])

theorem check_code_at (i : ℕ) : checkCodeAt c a x i = trialCode c x a i := by
  rw [checkCodeAt,(trial_ops _ _).1]; rfl

def rawTrial (s : List Bool) (i : ℕ) :=
  (executeBits (segmentReader L m s) (checkCodeAt c a x i)).stack.headD false

def LegalSource (L : ℕ → Type) [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    (m : ℕ) (s : List Bool) := ∃ D : InputFamily L m, sourceBits D = s

variable (D : InputFamily L m)

theorem raw_trial (i : ℕ) : rawTrial c a x (sourceBits D) i = trialBit c x D a i := by
  rw [rawTrial,check_code_at,execute_bits,segment_reader]; rfl

theorem raw_stop {s : List Bool} (h : LegalSource L m s) : ∃ j, rawTrial c a x s j = true := by
  obtain ⟨R,rfl⟩ := h
  obtain ⟨i,t⟩ := trial_stop c x R a
  exact ⟨i,(raw_trial c a x R i).trans t⟩

/-- This loop receives the size, a default vertex and a bit string.
Legality is needed for termination only. The numerical cutoff is absent. -/
def rawIndex (s : List Bool) (h : LegalSource L m s) :=
  Nat.find (raw_stop c a x h)

omit [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)] in
theorem legal_bits : LegalSource L m (sourceBits D) := ⟨D,rfl⟩

theorem raw_index : rawIndex c a x (sourceBits D) (legal_bits D) = stopBit c x D a := by
  apply le_antisymm
  · exact Nat.find_min' (raw_stop c a x (legal_bits D))
      ((raw_trial c a x D _).trans (Nat.find_spec (trial_stop c x D a)))
  exact Nat.find_min' (trial_stop c x D a)
    ((raw_trial c a x D _).symm.trans (Nat.find_spec (raw_stop c a x (legal_bits D))))

def rawScan (i : ℕ) := ∑ j ∈ range (i+1), (controlSteps (checkCodeAt c a x j)+1)

theorem raw_scan :
    rawScan c a x (stopBit c x D a) ≤ 16*scanPulses c x D a := by
  rw [rawScan,scanPulses,mul_sum]
  apply sum_le_sum
  intro j _
  rw [check_code_at]
  have := control_steps (trialCode c x a j)
  omega

variable [Fintype (L 0)] [Encodable (L 0)]

def rawPage (s : List Bool) (i : ℕ) :=
  (executeBits (segmentReader L m s) (pageProgram (UniversalSchedule a i) c x i)).out

theorem raw_page (i : ℕ) : rawPage c a x (sourceBits D) i = PageResult c x D a i := by
  rw [rawPage,execute_bits,segment_reader]; rfl

end SparseFO
