module
public import SparseFO.BitRelations

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    (c : SymbolIndex L) {w m : ℕ} (x : Fin m)

/-- The program depends on the size, the public vocabulary and the
formula. No relation bit is inspected during unrolling. -/
def formulaGate : FormulaCode → List (Fin m) → Circuit ℕ
  | .eq i j,v => bitLiteral (decide (Lookup x v i = Lookup x v j))
  | .rel r l,v => relationGate c r (ArgsAt x v l)
  | .neg p,v => .neg (formulaGate p v)
  | .both p q,v => .both (formulaGate p v) (formulaGate q v)
  | .bind _ _ p,v => formulaGate p (x::v)
  | .ex p,v => anyBits (fun y => formulaGate p (y::v)) (List.finRange m)

def formulaPlan (L : ℕ → Type) [Fintype (SymbolSet L)] (w : ℕ) : FormulaCode → LoopBound
  | .eq _ _ => .fixed 2
  | .rel _ _ => relationPlan L w
  | .neg p => (formulaPlan L w p).plus (.fixed 1)
  | .both p q => ((formulaPlan L w p).plus (formulaPlan L w q)).plus (.fixed 1)
  | .bind _ _ p => formulaPlan L w p
  | .ex p => (linearSlot.times ((formulaPlan L w p).plus (.fixed 5))).plus (.fixed 2)

theorem formula_gate (D : InputFamily L m) (p : FormulaCode) (v : List (Fin m)) :
    RunBits (bitInput D) (formulaGate c x p v) =
    (CheckCode (tapeTable (loadInput c x (sendInput D)) x) p v).1 := by
  induction p generalizing v with
  | eq i j => exact (bit_literal _ _).1
  | rel r l => exact relation_gate c x D r _
  | bind _ _ _ ih => exact ih (x::v)
  | neg _ ih => simp only [formulaGate,RunBits,CheckCode,ih]
  | both _ _ ih jh => simp only [formulaGate,RunBits,CheckCode,ih,jh]
  | ex p ih =>
    apply Bool.eq_iff_iff.mpr
    simp only [formulaGate,any_bits,CheckCode,scan_values,tapeTable,ih]

theorem formula_plan (a : Fits L w) (p : FormulaCode) (v : List (Fin m)) :
    (bitCode (formulaGate c x p v)).length ≤ (formulaPlan L w p).atSize m := by
  induction p generalizing v with
  | eq i j =>
    rw [formulaGate]
    exact (bit_literal (fun _ => false) _).2.trans (loops_fixed 2 _)
  | rel r l => exact relation_plan c a r _
  | neg p ih =>
    rw [formulaGate,bitCode,List.length_append,List.length_singleton]
    exact loops_plus (ih _) (loops_fixed _ _)
  | both p q ih jh =>
    rw [formulaGate,bitCode,List.length_append,List.length_append,List.length_singleton]
    exact loops_plus (loops_plus (ih _) (jh _)) (loops_fixed _ _)
  | bind _ _ _ ih => exact ih _
  | ex p ih =>
    rw [formulaGate]
    exact (any_length _ _ (fun y => ih (y::v))).trans (loops_plus
      (loops_times (by rw [List.length_finRange]; exact (Nat.le_succ _).trans (linear_slot _))
        (loops_plus le_rfl (loops_fixed _ _))) (loops_fixed _ _))

theorem formula_machine (D : InputFamily L m) (a : Fits L w) (p : FormulaCode) (v : List (Fin m))
    (s o : List Bool) :
    let t := loadInput c x (sendInput D)
    let prog := bitCode (formulaGate c x p v)
    pulseRun (bitInput D) ⟨0,s,o⟩ prog = ⟨0,(tapeEval t x p v).1::s,o⟩ ∧
    prog.length ≤ (formulaPlan L w p).atSize m := by
  refine ⟨?_,formula_plan c x a p v⟩
  simp only [bit_code,formula_gate,tape_eval]

end SparseFO
