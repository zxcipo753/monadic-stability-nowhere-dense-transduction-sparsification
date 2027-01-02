module
public import SparseFO.Logic

@[expose] public section
open Function Finset
namespace SparseFO

/-- One sequential file per symbol. A dense file consists of one bit
string, a list file of records with unary coordinates and delimiters. -/
abbrev BitFiles := List (List Bool × List (List Bool))

def fileCells (f : List Bool × List (List Bool)) :=
  f.1.length + (f.2.map fun r => r.length+1).sum + 2

def inputCells (d : BitFiles) := (d.map fileCells).sum + 1

def stackCells (v : List ℕ) := (v.map Nat.succ).sum + 1

inductive WordOp where
  | cat | times | div | mod | eq | lt | neg | both | existsBit | dense | listed
  deriving DecidableEq

def tallyBits (k : ℕ) := List.replicate k true

def testHead (v : List Bool) := v.headD false

def wordValue (d : BitFiles) (x y : List Bool) : WordOp → List Bool
  | .cat => x ++ y
  | .times => tallyBits (x.length * y.length)
  | .div => tallyBits (x.length / y.length)
  | .mod => tallyBits (x.length % y.length)
  | .eq => [decide (x.length = y.length)]
  | .lt => [decide (x.length < y.length)]
  | .neg => [!testHead x]
  | .both => [testHead x && testHead y]
  | .existsBit => [x.any id]
  | .dense => [(((d[x.length]?).getD ([],[])).1[y.length]?).getD false]
  | .listed => [((d[x.length]?).getD ([],[])).2.contains y]

/-- All loops bind one unary counter (de Bruijn index zero). The
program has no access to types, formulas, tuples or Lean functions. -/
inductive Prog where
  | lit (n : ℕ)
  | arg (i : ℕ)
  | size
  | op (b : WordOp) (p q : Prog)
  | collect (count body : Prog)
  | branch (guard yes no : Prog)
  deriving DecidableEq

def Prog.eval (m : ℕ) (d : BitFiles) : Prog → List ℕ → List Bool
  | .lit n, _ => tallyBits n
  | .arg i, v => tallyBits (v[i]?.getD 0)
  | .size, _ => tallyBits m
  | .op b p q, v => wordValue d (p.eval m d v) (q.eval m d v) b
  | .branch t p q,v => if testHead (t.eval m d v) then p.eval m d v else q.eval m d v
  | .collect p q, v =>
    (List.finRange (p.eval m d v).length).flatMap fun i => q.eval m d (i.val :: v)

/-- A fixed sweep schedule. Digits, delimiters and temporary heads
occupy individual cells. The two nested sweeps allow repeated subtraction,
copying a factor once per stroke, or rewinding a key after each record. -/
def doubleSweep (a : ℕ) := (a+1)*(8*(a+1))

def opTicks (d : BitFiles) (x y : List Bool) : WordOp → ℕ
  | .cat | .eq | .lt => 4*(x.length+y.length+1)
  | .times | .div | .mod => doubleSweep (x.length+y.length)
  | .neg | .both | .existsBit => 2*(x.length+y.length+1)
  | .dense | .listed => doubleSweep (inputCells d+x.length+y.length)

/-- Charge the counter initialization, index copy and rewind, the
complete body at each counter value, and a transfer into the output
stream. Count the terminating test even at zero. -/
def Prog.steps (m : ℕ) (d : BitFiles) : Prog → List ℕ → ℕ
  | .lit n, _ => 2*(n+1)
  | .arg i, v => 4*(stackCells v+i+1)
  | .size, _ => 2*(m+1)
  | .op b p q, v => 1 + p.steps m d v + q.steps m d v +
    opTicks d (p.eval m d v) (q.eval m d v) b
  | .branch t p q,v => 2 + t.steps m d v +
    (if testHead (t.eval m d v) then p.steps m d v else q.steps m d v)
  | .collect p q, v =>
    let n := (p.eval m d v).length
    2*(n+1) + p.steps m d v +
      ((List.finRange n).map fun i => 4*(i.val+1) + q.steps m d (i.val :: v)
        + 2*((q.eval m d (i.val :: v)).length+1)).sum

theorem stack_lookup (v : List ℕ) (i : ℕ) : v[i]?.getD 0 ≤ stackCells v := by
  induction v generalizing i with
  | nil => simp
  | cons x v ih =>
    cases i with
    | zero => simp [stackCells]; omega
    | succ j =>
      specialize ih j
      simp only [List.getElem?_cons_succ, stackCells,List.map_cons,List.sum_cons] at ih ⊢
      omega

theorem stack_push (v : List ℕ) (i : ℕ) : stackCells (i::v) = stackCells v + (i+1) := by
  simp only [stackCells,List.map_cons,List.sum_cons]; omega

theorem op_length (d : BitFiles) (x y : List Bool) (b : WordOp) :
    (wordValue d x y b).length ≤ opTicks d x y b := by
  have h := Nat.div_le_self x.length y.length
  have r := Nat.mod_le x.length y.length
  have e : x.length*y.length ≤ doubleSweep (x.length+y.length) := by
    exact Nat.mul_le_mul (by omega) (by omega)
  have t (n : ℕ) : n+1 ≤ doubleSweep n :=
    Nat.le_mul_of_pos_right _ (by omega)
  have := t (x.length+y.length)
  have := t (inputCells d+x.length+y.length)
  cases b <;> simp only [wordValue,opTicks,List.length_append,tallyBits,List.length_replicate,
    List.length_cons,List.length_nil] <;> omega

theorem word_length (m : ℕ) (d : BitFiles) (v : List ℕ) (p : Prog) :
    (p.eval m d v).length ≤ p.steps m d v := by
  induction p generalizing v with
  | lit => simp [Prog.eval,Prog.steps,tallyBits]; omega
  | size => simp [Prog.eval,Prog.steps,tallyBits]; omega
  | arg i =>
    simp only [Prog.eval,Prog.steps,tallyBits,List.length_replicate]
    have := stack_lookup v i
    omega
  | op b p q => exact (op_length _ _ _ _).trans (Nat.le_add_left _ _)
  | branch t p q _ x y =>
    rw [Prog.eval,Prog.steps]
    split
    · exact (x v).trans (Nat.le_add_left _ _)
    exact (y v).trans (Nat.le_add_left _ _)
  | collect p q _ _ =>
    rw [Prog.eval,Prog.steps,List.length_flatMap]
    apply le_trans _ (Nat.le_add_left _ _)
    generalize List.finRange _ = l
    induction l with
    | nil => exact le_rfl
    | cons i l ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
      exact Nat.add_le_add (by omega) ih

end SparseFO
