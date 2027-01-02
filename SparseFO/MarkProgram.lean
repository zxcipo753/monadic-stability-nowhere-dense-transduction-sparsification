module
public import SparseFO.ScanLocal

@[expose] public section
open Function Finset
namespace SparseFO

abbrev MarkInput (n : ℕ) (P : Type) := P → Fin n → Bool
abbrev ReplyBits (J : Type) (k Q : ℕ) := Frozen J k Q → Fin k → Bool

/-- All fields are chosen in preprocessing. Distances here are in
the intact cluster. The parent and child share the original indices. -/
structure BlockData (n k : ℕ) where
  cluster : Finset (Fin n)
  child : Finset (Fin n)
  gone : Fin k → Fin n
  edge : Fin n → Fin n → Bool
  near : ℕ → Fin n → Fin n → Bool

variable {n k Q : ℕ} {P J I : Type}

def frozenBits (D : BlockData n k) (f : MarkInput n J) : MarkInput n (Frozen J k Q)
  | .old j => f j
  | .member => fun x => decide (x ∈ D.cluster)
  | .same z => fun x => decide (x = D.gone z)
  | .neighbor z => fun x => D.edge x (D.gone z)
  | .ball z r => fun x => D.near r x (D.gone z)

def replyBits (D : BlockData n k) (f : MarkInput n J) : ReplyBits J k Q :=
  fun u z => frozenBits D f u (D.gone z)

def readReplies (t : ReplyBits J k Q) : RepliesAt J k Q := fun u z => t u z = true

def selectColumn (s : Finset (Fin n)) (a : Fin n → Bool)
    (near : Fin n → Fin n → Bool) : Fin n → Bool :=
  let v := s.filter fun x => a x
  if h : v.Nonempty then near (v.min' h) else fun _ => false

/-- Each node produces one array, or broadcasts a single truth bit.
At a fork the old columns are computed once. Each child run gives a
whole array or a sentence. The route selects among these stored arrays. -/
inductive MarkProgram (n Q : ℕ) : Type → Type 1 where
  | read {P : Type} (p : P) : MarkProgram n Q P
  | combine {P I : Type} [Fintype I] (src : I → MarkProgram n Q P)
      (table : (I → Bool) → Bool) : MarkProgram n Q P
  | any {P : Type} (s : Finset (Fin n)) (src : MarkProgram n Q P) : MarkProgram n Q P
  | around {P : Type} (s : Finset (Fin n)) (near : Fin n → Fin n → Bool)
      (src : MarkProgram n Q P) : MarkProgram n Q P
  | split {P J I : Type} [Fintype J] [Fintype I] {k : ℕ} (data : I → BlockData n k)
      (route : Fin n → I) (which : Fin n → Option (Fin k))
      (src : J → MarkProgram n Q P)
      (sub : I → Option (Fin k) → ReplyBits J k Q → MarkProgram n Q (Frozen J k Q)) :
      MarkProgram n Q P

def runMarks : {P : Type} → MarkProgram n Q P → MarkInput n P → Fin n → Bool
  | _,.read p,f => f p
  | _,@MarkProgram.combine _ _ _ _ _ src tab,f =>
    let b := fun i => runMarks (src i) f
    fun x => tab (fun i => b i x)
  | _,.any s p,f =>
    let a := runMarks p f
    let bit := decide (∃ x ∈ s, a x = true)
    fun _ => bit
  | _,.around s near p,f => selectColumn s (runMarks p f) near
  | _,@MarkProgram.split _ _ _ _ _ _ _ _ data route which src sub,f =>
    let a := fun j => runMarks (src j) f
    let tables := fun i z => runMarks (sub i z (replyBits (data i) a)) (frozenBits (data i) a)
    fun x => tables (route x) (which x) x

/-- Indexed array operations. Count the Boolean table lookup and its
inputs, the two scans for a ball, and the construction of each frozen
column on the surviving vertices and on the removed list. Charge all
reply branches even when just one is used. -/
def joinRate (J : Type) [Fintype J] (k Q : ℕ) :=
  4 + (Fintype.card (Frozen J k Q)+1)*(k+2)

open scoped Classical in
noncomputable def arrayWork : {P : Type} → MarkProgram n Q P → ℕ → ℕ
  | _,.read _,m => m+1
  | _,@MarkProgram.combine _ _ _ I _ src _,m =>
    (Fintype.card I+Fintype.card (I → Bool))*(m+1) + ∑ i, arrayWork (src i) m
  | _,.any _ p,m => 2*(m+1)+arrayWork p m
  | _,.around _ _ p,m => 3*(m+1)+arrayWork p m
  | _,@MarkProgram.split _ _ _ J _ _ _ k D _ _ src sub,m =>
    (∑ j, arrayWork (src j) m) + 2*(m+1) +
    ∑ i, (joinRate J k Q * ((D i).cluster.card+1) +
      ∑ z, ∑ r, arrayWork (sub i z r) (D i).child.card)

end SparseFO
