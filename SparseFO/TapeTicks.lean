module
public import SparseFO.TapeCode

@[expose] public section
open Function Finset
namespace SparseFO
variable {n k m : ℕ} {P D R : Type}

/-- One visit per opcode, operand and written slot. Enter reads its
register count and materializes the pop vector. Leave is a stack pop. -/
def opcodeTicks (a : D → ℕ) (b : R → ℕ) : TapeOp n D R → ℕ
  | .put t l => 1 + (1+gateVisits a t) + (l.map (fun z => 1+gateVisits a z)).sum
  | .fetch keys t l => 1 + (keys.map fun z => 1+pinVisits a z.2).sum + (1+b t) +
      (l.map fun z => 1 + b z).sum
  | .choose z => 1 + pinVisits a z
  | .enter m => m+1
  | .leave => 1

def tapeTicks (a : D → ℕ) (b : R → ℕ) (t : List (TapeOp n D R)) := (t.map (opcodeTicks a b)).sum

theorem tape_ticks_append (a : D → ℕ) (b : R → ℕ) (u v : List (TapeOp n D R)) :
    tapeTicks a b (u ++ v) = tapeTicks a b u + tapeTicks a b v := by
  simp [tapeTicks]

theorem tape_ticks_single (a : D → ℕ) (b : R → ℕ) (u : TapeOp n D R) :
    tapeTicks a b [u] = opcodeTicks a b u := by simp [tapeTicks]

theorem batch_ticks (a : D → ℕ) (b : R → ℕ) (t : Fin m → List (TapeOp n D R)) :
    tapeTicks a b ((List.finRange m).reverse.flatMap t) = ∑ i, tapeTicks a b (t i) := by
  have h (l : List (Fin m)) :
      tapeTicks a b (l.reverse.flatMap t) = (l.map (fun i => tapeTicks a b (t i))).sum := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.reverse_cons,List.flatMap_append,List.flatMap_singleton,tape_ticks_append,ih,
        List.map_cons,List.sum_cons,add_comm]
  have e : (List.finRange m).toFinset = univ := by ext; simp
  rw [h,← List.sum_toFinset _ (List.nodup_finRange m),e]

theorem numeric_pin_ticks (a : D → ℕ) (f : P → ℕ) (z : WirePort P D) :
    pinVisits a (numberPort f z) = pinVisits a z := by cases z <;> rfl

theorem numeric_cell_ticks (a : D → ℕ) (f : P → ℕ) (z : CellMux P D) :
    gateVisits a (numberCell f z) = gateVisits a z := by
  induction z with
  | wire => simp only [gateVisits,numberCell,numeric_pin_ticks]
  | mux _ _ _ ih jh => simp only [gateVisits,numberCell,numeric_pin_ticks,ih,jh]

theorem tape_ticks (a : D → ℕ) (b : R → ℕ) (p : PanelCode n D R P) (f : P → ℕ) :
    tapeTicks a b (tapeOf f p) ≤ 2*panelVisits a b p := by
  induction p with
  | put t l =>
    simp only [tapeOf,tape_ticks_single,opcodeTicks,numeric_cell_ticks,panelVisits,
      List.map_map,comp_def]; omega
  | fetch k t l =>
    simp only [tapeOf,tape_ticks_single,opcodeTicks,numberPair,numeric_pin_ticks,panelVisits,
      List.map_map,comp_def]; omega
  | bank m jobs body ih tail =>
    rw [tapeOf,tape_ticks_append,tape_ticks_append,tape_ticks_append,batch_ticks,
      tape_ticks_single,tape_ticks_single,opcodeTicks,opcodeTicks,panelVisits,sum_add_distrib]
    specialize tail Fin.val
    have e := sum_le_sum (s := univ) (fun i _ => ih i f)
    rw [← mul_sum] at e
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    omega
  | mux t p q ih jh =>
    rw [tapeOf,tape_ticks_append,tape_ticks_append,tape_ticks_single,opcodeTicks,
      numeric_pin_ticks,panelVisits]
    specialize ih f
    specialize jh f
    omega

end SparseFO
