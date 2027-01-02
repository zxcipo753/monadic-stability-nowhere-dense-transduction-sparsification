module
public import SparseFO.PricedPrograms

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] {m w : ℕ}
    [Fintype (L 0)] [Encodable (L 0)] [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    (c : SymbolIndex L) (a : Fits L w) (x : Fin m) (s : List Bool)

def fixedCost (i : ℕ) :=
  pricedPage c a x s i + filingSteps c a x s i + scanForms (UniversalSchedule a i) c x i

def directCost (i : ℕ) :=
  (∑ j ∈ range (i+1), pricedTest c a x s j) + fixedCost c a x s i

def compiledPlans (k : ℕ) :=
  let p := filePlans c a (codeAllowance c a) k
  let q := fun i => scanLimit (UniversalSchedule a i) c i
  (p.1.plus (q k),p.2.plus (LoopBound.join fun i : Fin (k+1) => q i))

def compiledOutput (i : ℕ) :=
  readSeats (UniversalSchedule a i) m i (compiledPage c a x s i).1.out

theorem compiled_output (i : ℕ) :
    compiledOutput c a x s i = machineFile c a x s i := by
  rw [compiledOutput,compiled_page]; rfl

theorem direct_cost (i : ℕ) :
    directCost c a x s i ≤ runBill c a x (codeAllowance c a) s i + filingSteps c a x s i +
      scanForms (UniversalSchedule a i) c x i := by
  rw [directCost,fixedCost,runBill,← add_assoc,← add_assoc]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (sum_le_sum fun j _ => priced_test c a x s j) (priced_page c a x s i)) le_rfl) le_rfl

variable (D : InputFamily L m)

def compiledReport (k : ℕ) :=
  let raw := sourceBits D
  let i := machineIndex c a x raw (legal_bits D)
  let p := compiledPlans c a k
  let S := UniversalSchedule a
  FirstPass S (inputFamily D) i ∧ i ≤ k ∧
    SeatReport (S i) c x D i (compiledOutput c a x raw i) ∧
    SeatReport (S k) c x D k (compiledOutput c a x raw k) ∧
    fixedCost c a x raw k ≤ p.1.atSize m ∧ directCost c a x raw i ≤ p.2.atSize m

theorem compiled_report {k : ℕ} (ok : PassesAt (UniversalSchedule a) (inputFamily D) k) :
    compiledReport c a x D k := by
  obtain ⟨valid,le,u,v,b,d⟩ := recorded_files c a x D (codeAllowance c a) ok
  let i := machineIndex c a x (sourceBits D) (legal_bits D)
  refine ⟨valid,le,?_,?_,?_,?_⟩
  · rw [compiled_output]; exact u
  · rw [compiled_output]; exact v
  · exact loops_plus ((Nat.add_le_add (priced_page c a x _ k) le_rfl).trans b)
      (scan_forms (UniversalSchedule a k) c x k)
  exact (direct_cost c a x _ i).trans (loops_plus d (loops_join
    (fun j : Fin (k+1) => scanLimit (UniversalSchedule a j) c j)
    ⟨i,Nat.lt_succ_of_le le⟩ (scan_forms (UniversalSchedule a i) c x i)))

theorem direct_total : compiledReport c a x D (machineIndex c a x (sourceBits D) (legal_bits D)) :=
  compiled_report c a x D (machine_index c a x D).1

end SparseFO
