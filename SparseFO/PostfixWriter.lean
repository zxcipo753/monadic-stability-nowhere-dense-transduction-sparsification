module
public import SparseFO.TrialSearch

@[expose] public section
open Function Finset
namespace SparseFO

/-- A stack writer for the description language. Process the right child
first, putting new bits at the head of the output. A pending digit emits
at most one output cell per transition. -/
inductive PendingWord where
  | visit (p : Prog)
  | field (k : ℕ)
  | ones (k : ℕ)

abbrev PrintState := List PendingWord × List Bool

def printStep : PrintState → PrintState
  | ([],l) => ([],l)
  | (.ones 0 :: t,l) => (t,l)
  | (.ones (k+1) :: t,l) => (.ones k :: t,true :: l)
  | (.field k :: t,l) => (.ones k :: t,false :: l)
  | (.visit (.lit k) :: t,l) => (.field (14+2*k) :: t,l)
  | (.visit (.arg k) :: t,l) => (.field (15+2*k) :: t,l)
  | (.visit .size :: t,l) => (.field 0 :: t,l)
  | (.visit (.op op p q) :: t,l) => (.field (opNumber op) :: .visit q :: .visit p :: t,l)
  | (.visit (.branch a p q) :: t,l) => (.field 13 :: .visit q :: .visit p :: .visit a :: t,l)
  | (.visit (.collect p q) :: t,l) => (.field 1 :: .visit q :: .visit p :: t,l)

def writeFor : ℕ → PrintState → PrintState
  | 0,s => s
  | k+1,s => writeFor k (printStep s)

theorem write_for (a b : ℕ) (s : PrintState) : writeFor (a+b) s = writeFor b (writeFor a s) := by
  induction a generalizing s with
  | zero => rw [zero_add,writeFor]
  | succ a ih => rw [Nat.succ_add,writeFor,ih,writeFor]

theorem write_ones (k : ℕ) (t : List PendingWord) (l : List Bool) :
    writeFor (k+1) (.ones k::t,l) = (t,tallyBits k ++ l) := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    rw [writeFor,printStep,ih]
    simp [tallyBits,List.replicate_succ']

theorem write_field (k : ℕ) (t : List PendingWord) (l : List Bool) :
    writeFor (k+2) (.field k::t,l) = (t,fieldWord k ++ l) := by
  rw [writeFor,printStep,write_ones,fieldWord,List.append_assoc]; rfl

def printLength : Prog → ℕ
  | .lit k => (14+2*k+2)+1
  | .arg k => (15+2*k+2)+1
  | .size => (0+2)+1
  | .op op p q => (opNumber op+2+printLength q+printLength p)+1
  | .branch a p q => (13+2+printLength q+printLength p+printLength a)+1
  | .collect p q => (1+2+printLength q+printLength p)+1

theorem print_length_exact (p : Prog) (t : List PendingWord) (l : List Bool) :
    writeFor (printLength p) (.visit p::t,l) = (t,p.bits ++ l) := by
  induction p generalizing t l with
  | lit | arg | size => rw [printLength,writeFor,printStep,write_field,Prog.bits]
  | op _ p q i j | collect p q i j =>
    rw [printLength,writeFor,printStep,write_for,write_for,write_field,j,i,Prog.bits]
    simp only [List.append_assoc]
  | branch a p q h i j =>
    rw [printLength,writeFor,printStep,write_for,write_for,write_for,write_field,j,i,h,Prog.bits]
    simp only [List.append_assoc]

def printFile (p : Prog) := (writeFor (printLength p) ([.visit p],[])).2

theorem print_file (p : Prog) : printFile p = p.bits := by
  simp only [printFile,print_length_exact,List.append_nil]

end SparseFO
