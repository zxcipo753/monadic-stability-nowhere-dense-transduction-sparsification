module
public import SparseFO.TapeScan

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Encodable (Σ n, L n)] [Fintype (PositiveSymbols L)]
    [Encodable (PositiveSymbols L)] [Fintype (L 0)] [Fintype (SymbolSet L)]
    (c : SymbolIndex L) {w : ℕ} (a : Fits L w) {m : ℕ}
    (s : InputTape m) (x : Fin m)

/-- The index and the matrix are computed with no cutoff parameter. -/
abbrev tapeScheme := UniversalSchedule a (tapeIndex s x c a)
abbrev tapeOrder := (indexedCandidates (tapeScheme c a s x) m).2
def tapeOutput := tapeMatrix s x c (tapeScheme c a s x) (tapeOrder c a s x)

def tapeWork := scanWork s x c a + matrixWork s x c (tapeScheme c a s x) (tapeOrder c a s x)

def tableCertificate (k : ℕ) :=
  let T := recordsBound c w
  (scanBudget c a k T).plus (LoopBound.join fun i : Fin (k+1) =>
    matrixBudget c (UniversalSchedule a i) T)

omit [Fintype (L 0)] [Fintype (SymbolSet L)] in
theorem tape_success :
    FirstPass (UniversalSchedule a) (SuppliedData c (tapeTable s x)) (tapeIndex s x c a) := by
  rw [tape_index]
  exact (direct_index c a _).1

theorem measured_prefix (R : InputRecords L m) (k : ℕ) (p : PassesAt (UniversalSchedule a) (recordsInput R) k) :
    tapeWork c a (recordsTape c R) x ≤ (tableCertificate c a k).atSize m := by
  let t := recordsTape c R
  have u := tape_success c a t x
  rw [show SuppliedData c (tapeTable t x) = _ from records_input c R x] at u
  have le := u.2 k p
  have bound := records_bound c a R
  refine loops_plus (scan_work _ _ _ _ _ bound le) ?_
  exact loops_join (fun i : Fin (k+1) => matrixBudget c (UniversalSchedule a i) (recordsBound c w))
    ⟨_,Nat.lt_succ_of_le le⟩ (matrix_work _ _ _ _ _ _ bound)

theorem tape_certificate (R : InputRecords L m) (h : LadderBook L)
    (mem : Gamma h _ (recordsInput R)) (r : ℕ) :
    let k := Cutoff c h a
    let t := recordsTape c R
    FirstPass (UniversalSchedule a) (recordsInput R) (tapeIndex t x c a) ∧
    tapeIndex t x c a ≤ k ∧
    validMatrix c (tapeTable t x) (tapeOrder c a t x) (tapeOutput c a t x)
      r (ShallowLimit c h a r k) ∧
    tapeWork c a t x ≤ (tableCertificate c a k).atSize m := by
  let t := recordsTape c R
  have pass := tape_success c a t x
  have eq : SuppliedData c (tapeTable t x) = recordsInput R := records_input c R x
  have u := pass
  rw [eq] at u
  have good := cutoff_valid c h a _ _ mem
  have le := u.2 _ good
  refine ⟨u,le,?_,measured_prefix c a x R _ good⟩
  unfold tapeOutput
  rw [tape_matrix]
  exact generated_valid c _ _ _ ((local_ok _ _).mp pass.1)
    (shallow_valid c h a r _ (eq.symm ▸ mem) le pass.1)

end SparseFO
