module
public import SparseFO.FirstRows

@[expose] public section
open Function Filter Finset
open Encodable
namespace SparseFO
section

variable {L : ℕ → Type} {I A U B X N : Type} {n : ℕ}

inductive Cell (I U B N : Type) where
  | live (i : I)
  | same (i j : I)
  | mark (i : I) (u : I ⊕ U)
  | edge (i j : I) (b : B)
  | truth (r : N)
  deriving Fintype

abbrev OutputCode (I U B N : Type) := Cell I U B N → FormulaCode
abbrev CandidateOrder (I A X : Type) (n : ℕ) := Fin n ≃ I × (A → X)

structure LayoutCode (A : Type) where
  count : ℕ
  pos : (A ⊕ A) ≃ Fin count

def Arguments (layout : LayoutCode A) (a b : A → X) :=
  List.ofFn (Sum.elim a b ∘ layout.pos.symm)

variable [DecidableEq X] (H : FiniteTable X) (layout : LayoutCode A)
    (z : OutputCode I U B N) (e : CandidateOrder I A X n)

def InspectCell (c : Cell I U B N) (i j : Fin n) :=
  CheckCode H (z c) (Arguments layout (e i).2 (e j).2)

def ScanRows : RowTests n where
  live i := (InspectCell H layout z e (.live (e i).1) i i).1
  same i j := (InspectCell H layout z e (.same (e i).1 (e j).1) i j).1

abbrev SavedRows := KeptRow (ScanRows H layout z e)

structure BitTables (U B N X : Type) where
  marks : U → X → Bool
  edge : B → X → X → Bool
  truth : N → Bool

def ReadBits (T : BitTables U B N X) : Facts U B N X where
  unary u i := T.marks u i = true
  binary b i j := T.edge b i j = true
  bit r := T.truth r = true

def EmitBits (d : Fin n) : BitTables (I ⊕ U) B N (SavedRows H layout z e) where
  marks u i := (InspectCell H layout z e (.mark (e i).1 u) i i).1
  edge b i j := (InspectCell H layout z e (.edge (e i).1 (e j).1 b) i j).1
  truth r := (InspectCell H layout z e (.truth r) d d).1

def MarkBit [DecidableEq B] (T : BitTables U B N X) : Tag U B N → Vertex B X → Bool
  | .base,.base _ | .marker,.marker => true
  | .left b,.left d _ | .right b,.right d _ => decide (b = d)
  | .data u,.base x => T.marks u x
  | .truth r,.marker => T.truth r
  | _,_ => false

def EdgeBit [DecidableEq B] (T : BitTables U B N X) : Vertex B X → Vertex B X → Bool
  | .base x,.left _ y | .base x,.right _ y => decide (x = y)
  | .left _ y,.base x | .right _ y,.base x => decide (x = y)
  | .left b x,.right d y | .right d y,.left b x => decide (b = d) && T.edge b x y
  | _,_ => false

omit [DecidableEq X] in
theorem mark_bit [DecidableEq B] (T : BitTables U B N X) (a x) :
    MarkBit T a x = true ↔ Mark (ReadBits T) a x := by
  cases a <;> cases x <;> simp [MarkBit,Mark,ReadBits]

theorem edge_bit [DecidableEq B] (T : BitTables U B N X) (x y) :
    EdgeBit T x y = true ↔ Edge (ReadBits T) x y := by
  cases x <;> cases y <;> simp [EdgeBit,Edge,ReadBits]

end
end SparseFO
