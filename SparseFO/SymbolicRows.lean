module
public import SparseFO.SymbolicFormulas

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    (G : SchemeData L) [SchemeWiring G] (c : SymbolIndex L) {m w : ℕ} (x : Fin m)

def reqCell (z : OutputCell G) (i j : RowId G m) :=
  reqFormula c x (installed (cellOps G c z))
    (Arguments (generatedLayout G) (rowsRadix G m i).2 (rowsRadix G m j).2)

def reqEarlier (i j : RowId G m) :=
  Circuit.both (reqLit (decide (j < i))) (reqCell G c x
    (.same (rowsRadix G m j).1 (rowsRadix G m i).1) j i)

def reqKeep (i : RowId G m) :=
  Circuit.both (reqCell G c x (.live (rowsRadix G m i).1) i i)
    (.neg (reqAny (reqEarlier G c x i) (List.finRange (rowTotal G m))))

def reqSeat : Seat G m → Request L m
  | .marker => .truth
  | .base i | .left _ i | .right _ i => reqKeep G c x i

def reqColor : SchemeColors G → Seat G m → Request L m
  | .base,.base _ | .marker,.marker => .truth
  | .left b,.left d _ | .right b,.right d _ => reqLit (decide (b = d))
  | .data u,.base i => reqCell G c x (.mark (rowsRadix G m i).1 u) i i
  | .truth r,.marker =>
    let i := matrixIndex (rowsRadix G m) x
    reqCell G c x (.truth r) i i
  | _,_ => reqLit false

def reqLink : Seat G m → Seat G m → Request L m
  | .base i,.left _ j | .base i,.right _ j => reqLit (decide (i = j))
  | .left _ j,.base i | .right _ j,.base i => reqLit (decide (i = j))
  | .left b i,.right d j | .right d j,.left b i =>
    .both (reqLit (decide (b = d)))
      (reqCell G c x (.edge (rowsRadix G m i).1 (rowsRadix G m j).1 b) i j)
  | _,_ => reqLit false

def reqOrigin (y : Fin m) : Seat G m → Request L m
  | .base i => reqLit (decide (matrixIndex (rowsRadix G m) y = i))
  | _ => reqLit false

def reqPort : PortBit G m → Request L m
  | .header b => reqLit b
  | .present i => reqSeat G c x i
  | .color u i => reqColor G c x u i
  | .link i j => reqLink G c x i j
  | .origin y i => reqOrigin G y i


theorem down_cell (z : OutputCell G) (i j : RowId G m) :
    wireDown (reqCell G c x z i j) = serialCellGate G c x z i j :=
  down_formula _ _ _ _

theorem down_keep (i : RowId G m) :
    wireDown (reqKeep G c x i) = serialKeepGate G c x i := by
  simp only [reqKeep,serialKeepGate,wireDown,down_cell,down_any,reqEarlier,
    down_lit]
  rfl

theorem down_seat (i : Seat G m) :
    wireDown (reqSeat G c x i) = serialSeatGate G c x i := by
  cases i <;> simp only [reqSeat,serialSeatGate,wireDown,down_keep]

theorem down_color (z : SchemeColors G) (i : Seat G m) :
    wireDown (reqColor G c x z i) = serialColorGate G c x z i := by
  cases z <;> cases i <;> simp only [reqColor,serialColorGate,wireDown,down_lit,down_cell]

theorem down_link (i j : Seat G m) :
    wireDown (reqLink G c x i j) = serialLinkGate G c x i j := by
  cases i <;> cases j <;> simp only [reqLink,serialLinkGate,wireDown,down_lit,down_cell]

theorem down_port (u : PortBit G m) :
    wireDown (reqPort G c x u) = serialPortGate G c x u := by
  cases u with
  | header => exact down_lit _
  | present => exact down_seat _ _ _ _
  | color => exact down_color _ _ _ _ _
  | link => exact down_link _ _ _ _ _
  | origin y i => cases i <;> simp only [reqPort,reqOrigin,serialPortGate,originGate,down_lit]

end SparseFO
