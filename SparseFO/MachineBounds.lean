module
public import SparseFO.PhysicalFiles

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] {m w : ℕ}
    [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    [Fintype (L 0)] [Encodable (L 0)]
    (c : SymbolIndex L) (a : Fits L w) (x : Fin m) (D : InputFamily L m)

variable (setup : ℕ → ℕ)

def runBill (s : List Bool) (i : ℕ) :=
  (∑ j ∈ range (i+1), testBill c a x setup s j) + graphBill c a x setup s i

def machinePlans (k : ℕ) :=
  let f := LoopBound.join fun j : Fin (k+1) => testBound c a setup j
  let g := LoopBound.join fun j : Fin (k+1) => graphBound c a setup j
  (graphBound c a setup k,((LoopBound.fixed (k+1)).times f).plus g)

theorem run_bill (s : List Bool) {i k : ℕ} (le : i ≤ k) :
    runBill c a x setup s i ≤ (machinePlans c a setup k).2.atSize m := by
  let f := fun j : Fin (k+1) => testBound c a setup j
  have b (j : ℕ) (h : j ∈ range (i+1)) :
      testBill c a x setup s j ≤ (LoopBound.join f).atSize m :=
    loops_join f ⟨j,lt_of_lt_of_le (mem_range.mp h) (Nat.succ_le_succ le)⟩
      (test_bill c a x setup s j)
  apply loops_plus _ (loops_join (fun j : Fin (k+1) => graphBound c a setup j)
    ⟨i,Nat.lt_succ_of_le le⟩ (graph_bill c a x setup s i))
  refine (sum_le_sum b).trans ?_
  rw [sum_const,card_range,smul_eq_mul]
  exact loops_times ((Nat.succ_le_succ le).trans (loops_fixed _ _)) le_rfl

def machineReport (k : ℕ) :=
  let s := sourceBits D
  let i := machineIndex c a x s (legal_bits D)
  let p := machinePlans c a setup k
  let S := UniversalSchedule a
  FirstPass S (inputFamily D) i ∧ i ≤ k ∧
    PortReport (S i) c x D i (machinePage c a x s i).1.out ∧
    PortReport (S k) c x D k (machinePage c a x s k).1.out ∧
    graphBill c a x setup s k ≤ p.1.atSize m ∧
    runBill c a x setup s i ≤ p.2.atSize m

theorem machine_report {k : ℕ} (h : PassesAt (UniversalSchedule a) (inputFamily D) k) :
    machineReport c a x D setup k := by
  have e := machine_index c a x D
  have l := e.2 k h
  exact ⟨e,l,machine_page c a x D _,machine_page c a x D _,
    graph_bill c a x setup _ _,run_bill c a x setup _ l⟩

theorem machine_total :
    machineReport c a x D setup (machineIndex c a x (sourceBits D) (legal_bits D)) :=
  machine_report c a x D setup (machine_index c a x D).1

omit [Fintype (L 0)] [Encodable (L 0)] in
theorem index_agreement :
    machineIndex c a x (sourceBits D) (legal_bits D) = stopBit c x D a := by
  have t := machine_index c a x D
  rw [trial_first]
  exact le_antisymm (t.2 _ (code_index c a x D).1) ((code_index c a x D).2 _ t.1)

end SparseFO
