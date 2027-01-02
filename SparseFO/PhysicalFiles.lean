module
public import SparseFO.HeadMachine

@[expose] public section
open Function Finset
namespace SparseFO
def launchHead (d : List Bool) (p : List Pulse × ℕ) :=
  let r := headLoop ⟨[],d,[],[]⟩ (controlFile p.1)
  (observed r.1,programWork p + r.2)

theorem launch_head (d : List Bool) (p : List Pulse × ℕ) :
    (launchHead d p).1 = executeBits d p.1 ∧
    (launchHead d p).2 ≤ 12*programWork p := by
  have g := head_loop ⟨[],d,[],[]⟩ p.1
  dsimp only [launchHead]
  rw [control_file,g.1,g.2,execute_bits]
  refine ⟨rfl,?_⟩
  unfold programWork controlSteps
  omega

variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] {m w : ℕ}
    [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    [Fintype (L 0)] [Encodable (L 0)]
    (c : SymbolIndex L) (a : Fits L w) (x : Fin m) (D : InputFamily L m)

def machineTest (s : List Bool) (i : ℕ) :=
  launchHead (fromShelf (readerShelf L m) s) (produceTest c a x i)

def machinePage (s : List Bool) (i : ℕ) :=
  launchHead (fromShelf (readerShelf L m) s) (producePage c x (UniversalSchedule a i) i)

omit [Fintype (L 0)] [Encodable (L 0)] in
theorem machine_test (i : ℕ) :
    ((machineTest c a x (sourceBits D) i).1.stack.headD false = true ↔
      PassesAt (UniversalSchedule a) (inputFamily D) i) := by
  rw [machineTest,(launch_head _ _).1,← trial_bit c x D a i,← file_trial c a x D i]
  rfl

omit [Fintype (L 0)] [Encodable (L 0)] in
theorem machine_stop {s : List Bool} (h : LegalSource L m s) :
    ∃ i, (machineTest c a x s i).1.stack.headD false = true := by
  obtain ⟨R,rfl⟩ := h
  exact ⟨_,(machine_test c a x R _).mpr (code_index c a x R).1⟩

def machineIndex (s : List Bool) (h : LegalSource L m s) := Nat.find (machine_stop c a x h)

omit [Fintype (L 0)] [Encodable (L 0)] in
theorem machine_index :
    FirstPass (UniversalSchedule a) (inputFamily D)
      (machineIndex c a x (sourceBits D) (legal_bits D)) := by
  exact ⟨(machine_test c a x D _).mp (Nat.find_spec (machine_stop c a x (legal_bits D))),
    fun i t => Nat.find_min' (machine_stop c a x (legal_bits D))
      ((machine_test c a x D i).mpr t)⟩

theorem machine_page (i : ℕ) :
    PortReport (UniversalSchedule a i) c x D i (machinePage c a x (sourceBits D) i).1.out := by
  rw [machinePage,(launch_head _ _).1]
  exact file_page c a x D i

/- Allow a separate cost for producing a description and its finite
dictionaries. It depends on the string index, independently of m. -/
variable (setup : ℕ → ℕ)

def testBill (s : List Bool) (i : ℕ) :=
  setup i + (pageVisits c a m s i + (machineTest c a x s i).2 + i + 1)

def graphBill (s : List Bool) (i : ℕ) :=
  setup i + (pageVisits c a m s i + (machinePage c a x s i).2)

def testBound (i : ℕ) :=
  (LoopBound.fixed (setup i)).plus ((LoopBound.fixed 12).times (trialAllowance c a i))

def graphBound (i : ℕ) :=
  (LoopBound.fixed (setup i)).plus ((LoopBound.fixed 12).times (finalAllowance c a i))

omit [Encodable (L 0)] in
theorem test_bill (s : List Bool) (i : ℕ) :
    testBill c a x setup s i ≤ (testBound c a setup i).atSize m := by
  apply loops_plus (loops_fixed _ _)
  apply le_trans _ (loops_times (loops_fixed 12 m) (trial_visits c a x s i))
  unfold machineTest trialVisits
  have := (launch_head (fromShelf (readerShelf L m) s) (produceTest c a x i)).2
  omega

theorem graph_bill (s : List Bool) (i : ℕ) :
    graphBill c a x setup s i ≤ (graphBound c a setup i).atSize m := by
  apply loops_plus (loops_fixed _ _)
  apply le_trans _ (loops_times (loops_fixed 12 m) (final_visits c a x s i))
  unfold machinePage finalVisits
  have := (launch_head (fromShelf (readerShelf L m) s)
    (producePage c x (UniversalSchedule a i) i)).2
  omega

end SparseFO
