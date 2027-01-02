module
public import SparseFO.BoundedOracle

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Encodable (Σ n, L n)] [Fintype (PositiveSymbols L)]
    [Encodable (PositiveSymbols L)] (c : SymbolIndex L) {w : ℕ} (a : Fits L w) (r : ℕ)

def tapeMinors (word : List Bool) (t : ℕ) (j : ℕ) :=
  tapeResult c word t (generatedMinor c (UniversalSchedule a j) r)

/-- Accept only when the search for the cutoff and every search
through that cutoff have succeeded in the supplied time. -/
def compileRound (word : List Bool) (t : ℕ) : Option (ℕ × ℕ) := do
  let k ← tapeResult c word t (counterCodes c a)
  let m ← collectLimits (tapeMinors c a r word t) (k+1)
  return (k,m+2)

variable (h : LadderBook L)

def finishBy :=
  max (stopCode c h _ (cutoff_exists c h a))
    ((range (Cutoff c h a+1)).sup fun j =>
      stopCode c h _ (minor_search_exists c h (UniversalSchedule a j) r))

def compiledBounds := (Cutoff c h a,ShallowLimit c h a r (Cutoff c h a))

theorem round_complete {t} (l : finishBy c a r h ≤ t) :
    compileRound c a r (sampleReplies h t) t = some (compiledBounds c a r h) := by
  have g := max_le_iff.mp l
  have ok : tapeResult c (sampleReplies h t) t (counterCodes c a) = some (Cutoff c h a) := by
    rw [tape_result c h _ (cutoff_exists c h a),ite_eq_left g.1]
    rfl
  have each (j : ℕ) (m : j < Cutoff c h a+1) :
      tapeMinors c a r (sampleReplies h t) t j = some (MinorLimit c h (UniversalSchedule a j) r) := by
    have z := (Finset.sup_le_iff.mp g.2) j (mem_range.mpr m)
    rw [tapeMinors,tape_result c h _ (minor_search_exists c h _ r),ite_eq_left z]
    rfl
  have y := collect_limits (g := fun j => MinorLimit c h (UniversalSchedule a j) r) _ each
  simp [compileRound,ok,y,compiledBounds,ShallowLimit]

omit [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)] in
theorem tape_sound (z : ℕ → FormulaCode) (e : AvailableCodes c h z)
    {t k} (hit : tapeResult c (sampleReplies h t) t z = some k) :
    k = resultCode c h z e := by
  rw [tape_result c h z e] at hit
  split at hit
  · exact Option.some.inj hit.symm
  contradiction

theorem round_sound {t p} (hit : compileRound c a r (sampleReplies h t) t = some p) :
    p = compiledBounds c a r h := by
  cases eq : tapeResult c (sampleReplies h t) t (counterCodes c a) with
  | none => simp [compileRound,eq] at hit
  | some k =>
    have v : k = Cutoff c h a := tape_sound c h _ (cutoff_exists c h a) eq
    subst k
    cases er : collectLimits (tapeMinors c a r (sampleReplies h t) t) (Cutoff c h a+1) with
    | none => simp [compileRound,eq,er] at hit
    | some m =>
      have y := limits_sound (g := fun j => MinorLimit c h (UniversalSchedule a j) r)
        (fun j _ u => tape_sound c h _ (minor_search_exists c h (UniversalSchedule a j) r) u) er
      simp [compileRound,eq,er] at hit
      rw [← hit,y]
      rfl

end SparseFO
