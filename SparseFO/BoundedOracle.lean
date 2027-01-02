module
public import SparseFO.OracleTape

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Encodable (Σ n, L n)] (c : SymbolIndex L)
    (h : LadderBook L)

def sampleReplies (h : LadderBook L) (t : ℕ) :=
  printReplies (QueryReplies h) (StageLimit t)

def tapeResult (word : List Bool) (t : ℕ) (z : ℕ → FormulaCode) :=
  firstRecorded (tryCode c z word) t

theorem stage_mono {u t} (l : u ≤ t) : StageLimit u ≤ StageLimit t :=
  Finset.sup_le fun _ hj => le_sup (f := fun i => ProbeBound (Nat.unpair i).2)
    (mem_range.mpr (lt_of_lt_of_le (mem_range.mp hj) (Nat.succ_le_succ l)))

theorem tape_result (z : ℕ → FormulaCode) (e : AvailableCodes c h z) (t : ℕ) :
    tapeResult c (sampleReplies h t) t z =
      if stopCode c h z e ≤ t then some (resultCode c h z e) else none := by
  have same (j : ℕ) (l : j ≤ t) :
      tryCode c z (sampleReplies h t) j = runCodes c (QueryReplies h) z j :=
    tape_replay c z _ (stage_mono l)
  have fail := (first_some _ e).choose_spec.2
  split
  next b =>
    exact first_found _ (fun i l => (same i (l.le.trans b)).trans (fail i l))
      ((same _ b).trans (result_hit c h z e)) b
  next b =>
    exact first_absent _ (fun i l => (same i l).trans (fail i (by
      exact lt_of_le_of_lt l (lt_of_not_ge b))))

def collectLimits (f : ℕ → Option ℕ) : ℕ → Option ℕ
  | 0 => some 0
  | j+1 => do
    let v ← collectLimits f j
    let u ← f j
    return max u v

theorem collect_limits {f : ℕ → Option ℕ} {g : ℕ → ℕ} (m : ℕ)
    (h : ∀ j < m, f j = some (g j)) :
    collectLimits f m = some ((range m).sup g) := by
  induction m with
  | zero => simp [collectLimits]
  | succ j ih =>
    rw [collectLimits,ih (fun i l => h _ (Nat.lt_succ_of_lt l)),h _ (Nat.lt_succ_self _),
      range_add_one,sup_insert]
    rfl

theorem limits_sound {f : ℕ → Option ℕ} {g : ℕ → ℕ}
    (h : ∀ j v, f j = some v → v = g j) {m k} (hit : collectLimits f m = some k) :
    k = (range m).sup g := by
  induction m generalizing k with
  | zero => simpa [collectLimits] using hit.symm
  | succ j ih =>
    cases e : collectLimits f j with
    | none => simp [collectLimits,e] at hit
    | some v =>
      cases eq : f j with
      | none => simp [collectLimits,e,eq] at hit
      | some u =>
        have b : max u v = k := Option.some.inj (by simpa [collectLimits,e,eq] using hit)
        rw [← b,ih e,h j u eq,range_add_one,sup_insert]

end SparseFO
