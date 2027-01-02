module
public import SparseFO.WordRegisters

@[expose] public section
open Function Finset
namespace SparseFO

def opNumber : WordOp → ℕ
  | .cat => 2
  | .times => 3
  | .div => 4
  | .mod => 5
  | .eq => 6
  | .lt => 7
  | .neg => 8
  | .both => 9
  | .existsBit => 10
  | .dense => 11
  | .listed => 12

def numberOp : ℕ → WordOp
  | 2 => .cat
  | 3 => .times
  | 4 => .div
  | 5 => .mod
  | 6 => .eq
  | 7 => .lt
  | 8 => .neg
  | 9 => .both
  | 10 => .existsBit
  | 11 => .dense
  | _ => .listed

def fieldWord (n : ℕ) := tallyBits n ++ [false]

def Prog.bits : Prog → List Bool
  | .lit n => fieldWord (14+2*n)
  | .arg i => fieldWord (15+2*i)
  | .size => fieldWord 0
  | .op b p q => p.bits ++ q.bits ++ fieldWord (opNumber b)
  | .branch t p q => t.bits ++ p.bits ++ q.bits ++ fieldWord 13
  | .collect p q => p.bits ++ q.bits ++ fieldWord 1

def popWord (k : ℕ) : List Prog → List Prog
  | q::p::t => (if k = 1 then .collect p q else .op (numberOp k) p q) :: t
  | _ => []

def popBranch : List Prog → List Prog
  | q::p::t::s => .branch t p q :: s
  | _ => []

def reduceWord (k : ℕ) (s : List Prog) : List Prog :=
  if k = 0 then .size :: s
  else if k < 13 then popWord k s
  else if k = 13 then popBranch s
  else if (k-14)%2 = 0 then .lit ((k-14)/2) :: s
  else .arg ((k-14)/2) :: s

/-- Streaming postfix assembler. The stack stores completed subtrees. -/
def assembleWords : List Bool → ℕ → List Prog → List Prog
  | [],_,s => s
  | true::l,k,s => assembleWords l (k+1) s
  | false::l,k,s => assembleWords l 0 (reduceWord k s)

def loaderSteps : List Bool → ℕ → ℕ
  | [],_ => 1
  | true::l,k => 3 + loaderSteps l (k+1)
  | false::l,k => 12 + doubleSweep (k+1) + loaderSteps l 0

def readImage (l : List Bool) := (assembleWords l 0 []).headD (.lit 0)

theorem load_field (n k : ℕ) (l : List Bool) (s : List Prog) :
    assembleWords (fieldWord n ++ l) k s = assembleWords l 0 (reduceWord (k+n) s) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [show fieldWord (n+1) ++ l = true::(fieldWord n ++ l) by
      simp [fieldWord,tallyBits,List.replicate_succ],assembleWords,ih,show k+1+n=k+(n+1) by omega]

theorem fold_op (b : WordOp) (p q : Prog) (s : List Prog) :
    reduceWord (opNumber b) (q::p::s) = .op b p q :: s := by cases b <;> rfl

theorem load_bits (p : Prog) (l : List Bool) (s : List Prog) :
    assembleWords (p.bits ++ l) 0 s = assembleWords l 0 (p::s) := by
  induction p generalizing l s with
  | lit n =>
    rw [Prog.bits,load_field,Nat.zero_add,reduceWord,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_left (by omega),show (14+2*n-14)/2 = n by omega]
  | arg n =>
    rw [Prog.bits,load_field,Nat.zero_add,reduceWord,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega),show (15+2*n-14)/2 = n by omega]
  | size => rw [Prog.bits,load_field]; rfl
  | op b p q a c =>
    rw [Prog.bits,List.append_assoc,List.append_assoc,a,c,load_field,Nat.zero_add,fold_op]
  | branch t p q a b c =>
    rw [Prog.bits,List.append_assoc,List.append_assoc,List.append_assoc,a,b,c,load_field]; rfl
  | collect p q a c =>
    rw [Prog.bits,List.append_assoc,List.append_assoc,a,c,load_field]; rfl

theorem image_roundtrip (p : Prog) : readImage p.bits = p := by
  have e := load_bits p [] []
  rw [List.append_nil] at e
  rw [readImage,e]; rfl

def imageValue (m : ℕ) (d : BitFiles) (l : List Bool) := (readImage l).eval m d []
def imageSteps (m : ℕ) (d : BitFiles) (l : List Bool) :=
  loaderSteps l 0 + (readImage l).steps m d []

theorem image_value (m : ℕ) (d : BitFiles) (p : Prog) :
    imageValue m d p.bits = p.eval m d [] := by rw [imageValue,image_roundtrip]

end SparseFO
