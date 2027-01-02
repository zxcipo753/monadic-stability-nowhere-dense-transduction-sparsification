module
public import SparseFO.TapeEncoding

@[expose] public section
open Function Finset
namespace SparseFO
variable {m : ℕ} (s : InputTape m) (x : Fin m)

/-- Sequential evaluation with a stack of unary arguments. Each scan
of an argument returns to the head of the stack. -/
def readIndex (m j : ℕ) : ℕ := 2 * (m+2) * (j+1)

def readArgs (m : ℕ) (l : List ℕ) := (l.map (readIndex m)).sum+2

def tapeEval : FormulaCode → List (Fin m) → Bool × ℕ
  | .eq i j,v =>
    let t := compareDigits (Lookup x v i).val (Lookup x v j).val
    (t.1,readIndex m i + readIndex m j + t.2 + 1)
  | .rel r l,v =>
    let t := tapeRead r (ArgsAt x v l) s
    (t.1,readArgs m l + t.2 + 2*(r+1) + 1)
  | .neg p,v =>
    let t := tapeEval p v
    (!t.1,t.2+1)
  | .both p q,v =>
    let a := tapeEval p v
    let b := tapeEval q v
    (a.1 && b.1,a.2+b.2+1)
  | .bind _ _ p,v =>
    let t := tapeEval p (x::v)
    (t.1,t.2+2*(m+2))
  | .ex p,v =>
    let t := ScanValues ((List.finRange m).map fun y => tapeEval p (y::v))
    (t.1,t.2+(m+1)*(4*(m+2)))

theorem tape_eval (p : FormulaCode) (v : List (Fin m)) :
    (tapeEval s x p v).1 = (CheckCode (tapeTable s x) p v).1 := by
  induction p generalizing v with
  | eq i j =>
    apply Bool.eq_iff_iff.mpr
    exact (compare_digits (Lookup x v i).val (Lookup x v j).val).1.trans (Fin.val_inj.trans decide_eq_true_iff.symm)
  | rel => rfl
  | neg _ ih | bind _ _ _ ih => simp only [tapeEval,CheckCode,tapeTable,ih]
  | both _ _ ih jh => simp only [tapeEval,CheckCode,ih,jh]
  | ex p ih =>
    apply Bool.eq_iff_iff.mpr
    simp only [tapeEval,CheckCode,tapeTable,scan_values,ih]

def digitBudget : LoopBound := ⟨4,1⟩
def indexBudget (j : ℕ) := digitBudget.times (.fixed (j+1))

def argsBudget : List ℕ → LoopBound
  | [] => .fixed 2
  | j::l => (indexBudget j).plus (argsBudget l)

def evalBudget (T : LoopBound) : FormulaCode → LoopBound
  | .eq i j => (((indexBudget i).plus (indexBudget j)).plus digitBudget).plus (.fixed 1)
  | .rel r l => (((argsBudget l).plus T).plus (.fixed (2*(r+1)))).plus (.fixed 1)
  | .neg p => (evalBudget T p).plus (.fixed 1)
  | .both p q => ((evalBudget T p).plus (evalBudget T q)).plus (.fixed 1)
  | .bind _ _ p => (evalBudget T p).plus digitBudget
  | .ex p => ((LoopBound.mk 1 1).times (evalBudget T p)).plus ⟨8,2⟩

theorem digit_bound (m : ℕ) : 2*(m+2) ≤ digitBudget.atSize m := by
  simp only [digitBudget,LoopBound.atSize,pow_one]
  omega

theorem index_bound (m j : ℕ) : readIndex m j ≤ (indexBudget j).atSize m :=
  loops_times (digit_bound m) (loops_fixed _ _)

theorem args_bound (m : ℕ) (l : List ℕ) : readArgs m l ≤ (argsBudget l).atSize m := by
  induction l with
  | nil => exact loops_fixed 2 m
  | cons j l ih =>
    simp only [readArgs,List.map_cons,List.sum_cons,add_assoc]
    exact loops_plus (index_bound m j) ih

theorem tape_cost (T : LoopBound) (h : tapeSpace s ≤ T.atSize m) (p : FormulaCode) (v : List (Fin m)) :
    (tapeEval s x p v).2 ≤ (evalBudget T p).atSize m := by
  induction p generalizing v with
  | eq i j =>
    have le := (compare_digits (Lookup x v i).val (Lookup x v j).val).2
    have t := (Lookup x v i).isLt
    exact loops_plus (loops_plus (loops_plus (index_bound m i) (index_bound m j))
      (le.trans (le_trans (by omega) (digit_bound m)))) (loops_fixed _ _)
  | rel r l => exact loops_plus (loops_plus (loops_plus (args_bound m l)
      ((tape_read _ _ s).2.trans h)) (loops_fixed _ _)) (loops_fixed _ _)
  | neg _ ih => exact loops_plus (ih _) (loops_fixed _ _)
  | bind _ _ _ ih => exact loops_plus (ih _) (digit_bound m)
  | both _ _ ih jh => exact loops_plus (loops_plus (ih _) (jh _)) (loops_fixed _ _)
  | ex p ih =>
    have a : (List.finRange m).length ≤ (LoopBound.mk 1 1).atSize m := by
      simp [LoopBound.atSize]
    have b : (m+1)*(4*(m+2)) ≤ (LoopBound.mk 8 2).atSize m := by
      simp only [LoopBound.atSize]
      nlinarith
    exact loops_plus ((scan_cost (List.finRange m) _ _ (fun y => ih (y::v))).trans
      (loops_times a le_rfl)) b

end SparseFO
