module
public import SparseFO.BatchEmitter
public import SparseFO.SymbolicRows

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] {m w : ℕ}
    [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    (c : SymbolIndex L) (a : Fits L w) (x : Fin m) (D : InputFamily L m)

def trialBuild (i : ℕ) := emitGate
  (reqFormula c x (installed (trialOps (UniversalSchedule a i) c)) []) []

theorem trial_build (i : ℕ) :
    let t := trialBuild c a x i
    let f := serialFormulaGate c x (generatedPrefix c a i) []
    t.1 = bitCode f ∧ programWork t ≤
      ((buildFactor L w).times (formulaPlan L w (generatedPrefix c a i))).atSize m := by
  have h := emit_gate a (reqFormula c x (installed (trialOps (UniversalSchedule a i) c)) []) []
  dsimp only at h
  rw [List.append_nil,down_formula,(trial_ops _ _).1] at h
  dsimp only [generatedPrefix,trialBuild]
  rw [(trial_ops _ _).1]
  refine ⟨h.1,program_work _ ?_ ?_⟩
  · rw [h.1]
    exact h.2
  rw [h.1]
  exact serial_formula_plan c x a _ _

def runTrial (s : List Bool) (i : ℕ) :=
  (executeBits (serialTape L m s) (trialBuild c a x i).1).stack.headD false

theorem run_trial (i : ℕ) : runTrial c a x (sourceBits D) i = trialBit c x D a i := by
  rw [runTrial,execute_bits,(trial_build c a x i).1,trialBit,trialCode]
  change (pulseRun (serialInput D) blankBits _).stack.headD _ = _
  rw [blankBits,bit_code,bit_code,serial_formula_gate,formula_gate]

theorem build_stop {s : List Bool} (h : LegalSource L m s) : ∃ j, runTrial c a x s j = true := by
  obtain ⟨R,rfl⟩ := h
  obtain ⟨j,t⟩ := trial_stop c x R a
  exact ⟨j,(run_trial c a x R j).trans t⟩

def buildIndex (s : List Bool) (h : LegalSource L m s) := Nat.find (build_stop c a x h)

theorem build_index : buildIndex c a x (sourceBits D) (legal_bits D) = stopBit c x D a := by
  exact le_antisymm (Nat.find_min' (build_stop c a x (legal_bits D))
    ((run_trial c a x D _).trans (Nat.find_spec (trial_stop c x D a))))
    (Nat.find_min' (trial_stop c x D a)
      ((run_trial c a x D _).symm.trans (Nat.find_spec (build_stop c a x (legal_bits D)))))

variable [Fintype (L 0)] [Encodable (L 0)] (G : SchemeData L) [SchemeWiring G]

def pageBuild (i : ℕ) := emitBatch (reqPort G c x) (portOrder G m i)

include a in
omit [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)] in
theorem page_build (i : ℕ) :
    let t := pageBuild c x G i
    t.1 = serialPageProgram G c x i ∧
      programWork t ≤ ((buildFactor L w).times (pagePlan G c w i)).atSize m := by
  have h := emit_batch a (reqPort G c x) (portOrder G m i)
  simp only [down_port] at h
  refine ⟨h.1,program_work _ ?_ ?_⟩
  · unfold pageBuild
    rw [h.1]
    exact h.2
  unfold pageBuild
  rw [h.1]
  exact serial_page_plan G c x a i

def runPage (s : List Bool) (i : ℕ) :=
  (executeBits (serialTape L m s) (pageBuild c x (UniversalSchedule a i) i).1).out

theorem run_page (i : ℕ) :
    PortReport (UniversalSchedule a i) c x D i (runPage c a x (sourceBits D) i) := by
  rw [runPage,execute_bits,(page_build c a x (UniversalSchedule a i) i).1]
  exact (serial_page_run _ c x D a i).2.2.1

end SparseFO
