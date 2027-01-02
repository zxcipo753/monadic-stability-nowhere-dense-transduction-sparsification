module
public import SparseFO.FetchPrograms

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (L 0)] [Encodable (L 0)] {m w : ℕ}
    (G : SchemeData L) [SchemeWiring G] (c : SymbolIndex L) (x : Fin m)

def fetchPrice : GateJob G m → ℕ
  | .value _ => 0
  | .keep i =>
    (fetchFormula G c (.live (rowsRadix G m i).1)).2 +
      ((List.finRange (rowTotal G m)).map fun j =>
        (fetchFormula G c (.same (rowsRadix G m j).1 (rowsRadix G m i).1)).2).sum
  | .cell z _ _ | .edge _ z _ _ => (fetchFormula G c z).2

theorem price_job (u : GateJob G m) :
    fetchPrice G c u ≤ (rowTotal G m+1)*fetchAllowance G c := by
  cases u with
  | value => exact Nat.zero_le _
  | cell z _ _ | edge _ z _ _ =>
    exact (fetch_formula G c z).2.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  | keep i =>
    rw [fetchPrice,add_mul,one_mul,add_comm _ (fetchAllowance G c)]
    apply Nat.add_le_add (fetch_formula G c _).2
    apply (list_ceiling _ _ (fetchAllowance G c) (fun j =>
      (fetch_formula G c (.same (rowsRadix G m j).1 (rowsRadix G m i).1)).2)).trans
    rw [List.length_finRange]

def scanForms (i : ℕ) :=
  ((portOrder G m i).map fun u => fetchPrice G c (describePort G x u)).sum

def scanLimit (i : ℕ) :=
  (portCountPlan G i).times (((radixLimit G).plus (.fixed 1)).times (.fixed (fetchAllowance G c)))

theorem scan_forms (i : ℕ) :
    scanForms G c x i ≤ (scanLimit G c i).atSize m := by
  refine (list_ceiling (portOrder G m i) _ _ (fun u => price_job G c (describePort G x u))).trans ?_
  exact loops_times (port_count_plan _ _ _)
    (loops_times (loops_plus (radix_limit _ _) (loops_fixed _ _)) (loops_fixed _ _))

variable [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]

def seedCharge := (loadOps (testPass G c)).2 +
  ((cellDirectory G).map fun z => (loadOps (cellPass G c z)).2 + (cellTrack G z).length + 1).sum

def seedLimit := loadingBound (testPass G c) +
  ((cellDirectory G).map fun z => loadingBound (cellPass G c z) + (cellTrack G z).length + 1).sum

theorem prices_sum {I : Type} (l : List I) (v w : I → ℕ)
    (le : ∀ i, v i ≤ w i) : (l.map v).sum ≤ (l.map w).sum := by
  induction l with
  | nil => exact le_rfl
  | cons z l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact Nat.add_le_add (le z) ih

theorem seed_charge : seedCharge G c ≤ seedLimit G c := by
  rw [seedCharge,seedLimit]
  refine Nat.add_le_add (test_pass G c).2 (prices_sum _ _ _ ?_)
  intro z
  exact Nat.add_le_add (Nat.add_le_add (cell_pass G c z).2 le_rfl) le_rfl

end SparseFO
