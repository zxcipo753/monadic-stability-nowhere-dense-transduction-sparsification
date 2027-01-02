module
public import SparseFO.PacketSearch

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] {m w : ℕ}
    [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    [Fintype (L 0)] [Encodable (L 0)]
    (c : SymbolIndex L) (a : Fits L w) (x : Fin m)

def packetPlans (k : ℕ) :=
  let p := compilerPlans c a k
  ((readerPlan L w).plus ((LoopBound.fixed 16).times p.1),
   ((LoopBound.fixed (k+2)).times (readerPlan L w)).plus ((LoopBound.fixed 16).times p.2))

def fixedBill (s : List Bool) (k : ℕ) :=
  readerCharge L m s + (installedSteps c a k +
    controlSteps (pageProgram (UniversalSchedule a k) c x k))

/-- Charge a complete normalization pass on each trial, including the
last one, and again before writing the graph directory. -/
def packetBill (s : List Bool) (i : ℕ) :=
  (i+2)*readerCharge L m s + (prefixSetup (installedSteps c a) i +
    (rawScan c a x i + controlSteps (pageProgram (UniversalSchedule a i) c x i)))

variable (D : InputFamily L m)

def packetReport (k : ℕ) :=
  let s := sourceBits D
  let i := rawIndex c a x s (legal_bits D)
  let S := UniversalSchedule a
  let p := packetPlans c a k
  FirstPass S (inputFamily D) i ∧ i ≤ k ∧
    PortReport (S i) c x D i (rawPage c a x s i) ∧
    PortReport (S k) c x D k (rawPage c a x s k) ∧
    fixedBill c a x s k ≤ p.1.atSize m ∧ packetBill c a x s i ≤ p.2.atSize m

theorem packet_report {k : ℕ} (pass : PassesAt (UniversalSchedule a) (inputFamily D) k) :
    packetReport c a x D k := by
  obtain ⟨f,b,t,u,l,v⟩ := costed_pages c a x D pass
  dsimp only [packetReport]
  rw [raw_index,raw_page,raw_page]
  refine ⟨f,b,t,u,?_,?_⟩
  · apply loops_plus (reader_charge a _ _)
    apply le_trans _ (loops_times (loops_fixed 16 _) l)
    have := control_steps (pageProgram (UniversalSchedule a k) c x k)
    omega
  apply loops_plus (loops_times ((Nat.add_le_add_right b 2).trans (loops_fixed _ _))
    (reader_charge a _ _))
  apply le_trans _ (loops_times (loops_fixed 16 _) v)
  dsimp only [SearchPulses]
  have := control_steps (pageProgram (UniversalSchedule a (stopBit c x D a)) c x (stopBit c x D a))
  have := raw_scan c a x D
  omega

theorem packet_total :
    let s := sourceBits D
    let i := rawIndex c a x s (legal_bits D)
    packetReport c a x D i := by
  apply packet_report
  rw [raw_index,trial_first]
  exact (code_index c a x D).1

end SparseFO
