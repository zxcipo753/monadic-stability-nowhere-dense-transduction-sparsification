module
public import SparseFO.SerialRows

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    (G : SchemeData L) [SchemeWiring G] (c : SymbolIndex L) {m w : ℕ} (x : Fin m)

def serialSeatGate : Seat G m → Circuit ℕ
  | .marker => .truth
  | .base i | .left _ i | .right _ i => serialKeepGate G c x i

def serialColorGate : SchemeColors G → Seat G m → Circuit ℕ
  | .base,.base _ | .marker,.marker => .truth
  | .left b,.left d _ | .right b,.right d _ => bitLiteral (decide (b = d))
  | .data u,.base i => serialCellGate G c x (.mark (rowsRadix G m i).1 u) i i
  | .truth r,.marker =>
    let i := matrixIndex (rowsRadix G m) x
    serialCellGate G c x (.truth r) i i
  | _,_ => bitLiteral false

def serialLinkGate : Seat G m → Seat G m → Circuit ℕ
  | .base i,.left _ j | .base i,.right _ j => bitLiteral (decide (i = j))
  | .left _ j,.base i | .right _ j,.base i => bitLiteral (decide (i = j))
  | .left b i,.right d j | .right d j,.left b i =>
    .both (bitLiteral (decide (b = d)))
      (serialCellGate G c x (.edge (rowsRadix G m i).1 (rowsRadix G m j).1 b) i j)
  | _,_ => bitLiteral false

variable (D : InputFamily L m)

theorem serial_seat_gate (i : Seat G m) :
    RunBits (serialInput D) (serialSeatGate G c x i) = true ↔
      ∃ j : ActiveSeat G c x D, liftSeat j = i := by
  constructor
  · cases i with
    | marker => exact fun _ => ⟨.marker,rfl⟩
    | base i => rw [serialSeatGate,serial_keep_gate]; exact fun h => ⟨.base ⟨i,h⟩,rfl⟩
    | left b i => rw [serialSeatGate,serial_keep_gate]; exact fun h => ⟨.left b ⟨i,h⟩,rfl⟩
    | right b i => rw [serialSeatGate,serial_keep_gate]; exact fun h => ⟨.right b ⟨i,h⟩,rfl⟩
  rintro ⟨j,rfl⟩
  cases j with
  | marker => rfl
  | base i | left _ i | right _ i => rw [liftSeat,serialSeatGate,serial_keep_gate]; exact i.property

theorem serial_color_gate (u : SchemeColors G) (i : ActiveSeat G c x D) :
    RunBits (serialInput D) (serialColorGate G c x u (liftSeat i)) = true ↔
      (portHost G c (loadInput c x (sendInput D)) x).unary u i := by
  apply Iff.trans _ (mark_bit (storedTable G c (loadInput c x (sendInput D)) x) u i)
  cases u <;> cases i <;>
    simp only [liftSeat,serialColorGate,MarkBit,RunBits,(bit_literal _ _).1,serial_cell_gate] <;> rfl

theorem serial_link_gate (i j : ActiveSeat G c x D) :
    RunBits (serialInput D) (serialLinkGate G c x (liftSeat i) (liftSeat j)) = true ↔
      (portHost G c (loadInput c x (sendInput D)) x).binary () i j := by
  apply Iff.trans _ (edge_bit (storedTable G c (loadInput c x (sendInput D)) x) i j)
  cases i <;> cases j <;>
    simp only [liftSeat,serialLinkGate,EdgeBit,RunBits,(bit_literal _ _).1,serial_cell_gate,
      decide_eq_true_eq,Subtype.ext_iff] <;> rfl

theorem serial_origin_gate (y : Fin m) (i : ActiveSeat G c x D) :
    RunBits (serialInput D) (originGate G y (liftSeat i)) = true ↔
      portPoint G c (loadInput c x (sendInput D)) x y = i := by
  cases i <;> simp [originGate,liftSeat,(bit_literal _ _).1,portPoint,Subtype.ext_iff]

end SparseFO
