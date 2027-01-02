module
public import SparseFO.WordPredicates

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
  {m : ℕ} {v : List ℕ}

def extendRegs (p : Prog) (f : ℕ → Prog) : ℕ → Prog
  | 0 => p
  | i+1 => f i

def bindRegs (f : ℕ → Prog) := extendRegs (.arg 0) fun j => (f j).shift 0

def formulaProg (c : SymbolIndex L) (fallback : Prog) :
    FormulaCode → (ℕ → Prog) → Prog
  | .eq i j,f => .op .eq (f i) (f j)
  | .rel r l,f => askRelation c r l f
  | .neg p,f => (formulaProg c fallback p f).compl
  | .both p q,f => (formulaProg c fallback p f).andAlso (formulaProg c fallback q f)
  | .bind _ _ p,f => formulaProg c fallback p (extendRegs fallback f)
  | .ex p,f => (Prog.collect .size (formulaProg c fallback p (bindRegs f))).any

variable (D : InputFamily L m) (x : Fin m)

theorem extend_regs {f : ℕ → Prog} {u : List (Fin m)} {p : Prog} {y : Fin m}
    (a : p.eval m (dataFiles D) v = tallyBits y.val) (h : regMatch D x f v u) :
    regMatch D x (extendRegs p f) v (y::u) := by
  intro j
  cases j with
  | zero => exact a
  | succ j => exact h j

theorem bind_regs {f : ℕ → Prog} {u : List (Fin m)} (y : Fin m) (h : regMatch D x f v u) :
    regMatch D x (bindRegs f) (y.val :: v) (y::u) := by
  apply extend_regs _ _ (y := y) rfl
  intro j
  rw [shift_zero,h j]

variable (c : SymbolIndex L)

/-- All input models use the first element as their default. -/
theorem formula_prog (p : FormulaCode) {f : ℕ → Prog} {u : List (Fin m)}
    (h : regMatch D x f v u) :
    (formulaProg c (.lit x.val) p f).eval m (dataFiles D) v =
    [(CheckCode (sourceTable c D x) p u).1] := by
  induction p generalizing f u v with
  | eq i j =>
    rw [formulaProg,Prog.eval,h,h,wordValue,tally_length,tally_length,CheckCode]
    apply congrArg (fun z => [z])
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Fin.val_inj]
    exact Iff.rfl
  | rel => exact ask_relation c D x _ _ h
  | neg p ih =>
    rw [formulaProg,Prog.compl,Prog.eval,ih h,wordValue,CheckCode]; rfl
  | both p q ih jh =>
    rw [formulaProg,Prog.andAlso,Prog.eval,ih h,jh h,wordValue,CheckCode]; rfl
  | bind _ _ p ih =>
    exact ih (extend_regs D x (p := .lit x.val) (y := x) rfl h)
  | ex p ih =>
    rw [formulaProg,collect_any (m := m) (d := dataFiles D) (v := v) .size _ (tally_length m)
      (fun y => (CheckCode (sourceTable c D x) p (y::u)).1) (fun y => ih (bind_regs D x y h)),CheckCode]
    apply congrArg (fun z => [z])
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true,scan_values]; rfl

def testProg (c : SymbolIndex L) (p : FormulaCode) :=
  formulaProg c (.lit 0) p (fun _ => .lit 0)

theorem test_prog (e : x.val = 0) (p : FormulaCode) :
    (testProg c p).eval m (dataFiles D) v = [(CheckCode (sourceTable c D x) p []).1] := by
  unfold testProg
  rw [← e]
  apply formula_prog
  intro j
  simp [Prog.eval,Lookup]

end SparseFO
