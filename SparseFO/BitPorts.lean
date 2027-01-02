module
public import SparseFO.BitRows

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    (G : SchemeData L) [SchemeWiring G] (c : SymbolIndex L) {m w : ℕ} (x : Fin m)

abbrev Seat (G : SchemeData L) [SchemeWiring G] (m : ℕ) := Vertex G.labels (RowId G m)

def liftSeat {B : Type} {n : ℕ} {T : RowTests n} : Vertex B (KeptRow T) → Vertex B (Fin n)
  | .base x => .base x.val
  | .left b x => .left b x.val
  | .right b x => .right b x.val
  | .marker => .marker

theorem lift_seat_inj {B : Type} {n : ℕ} {T : RowTests n} : Injective (liftSeat (B := B) (T := T)) := by
  intro i j; cases i <;> cases j <;> simp [liftSeat,Subtype.ext_iff]

def seatGate : Seat G m → Circuit ℕ
  | .marker => .truth
  | .base i | .left _ i | .right _ i => keepGate G c x i

def colorGate : SchemeColors G → Seat G m → Circuit ℕ
  | .base,.base _ | .marker,.marker => .truth
  | .left b,.left d _ | .right b,.right d _ => bitLiteral (decide (b = d))
  | .data u,.base i => cellGate G c x (.mark (rowsRadix G m i).1 u) i i
  | .truth r,.marker =>
    let i := matrixIndex (rowsRadix G m) x
    cellGate G c x (.truth r) i i
  | _,_ => bitLiteral false

def linkGate : Seat G m → Seat G m → Circuit ℕ
  | .base i,.left _ j | .base i,.right _ j => bitLiteral (decide (i = j))
  | .left _ j,.base i | .right _ j,.base i => bitLiteral (decide (i = j))
  | .left b i,.right d j | .right d j,.left b i =>
    .both (bitLiteral (decide (b = d)))
      (cellGate G c x (.edge (rowsRadix G m i).1 (rowsRadix G m j).1 b) i j)
  | _,_ => bitLiteral false

def originGate (y : Fin m) : Seat G m → Circuit ℕ
  | .base i => bitLiteral (decide (matrixIndex (rowsRadix G m) y = i))
  | _ => bitLiteral false

variable (D : InputFamily L m)

abbrev ActiveSeat := Vertex G.labels (KeptRow (rowTests G c (loadInput c x (sendInput D)) x))

theorem seat_gate (i : Seat G m) :
    RunBits (bitInput D) (seatGate G c x i) = true ↔
      ∃ j : ActiveSeat G c x D, liftSeat j = i := by
  constructor
  · cases i with
    | marker => exact fun _ => ⟨.marker,rfl⟩
    | base i => rw [seatGate,keep_gate]; exact fun h => ⟨.base ⟨i,h⟩,rfl⟩
    | left b i => rw [seatGate,keep_gate]; exact fun h => ⟨.left b ⟨i,h⟩,rfl⟩
    | right b i => rw [seatGate,keep_gate]; exact fun h => ⟨.right b ⟨i,h⟩,rfl⟩
  rintro ⟨j,rfl⟩
  cases j with
  | marker => rfl
  | base i | left _ i | right _ i => rw [liftSeat,seatGate,keep_gate]; exact i.property

theorem color_gate (u : SchemeColors G) (i : ActiveSeat G c x D) :
    RunBits (bitInput D) (colorGate G c x u (liftSeat i)) = true ↔
      (portHost G c (loadInput c x (sendInput D)) x).unary u i := by
  apply Iff.trans _ (mark_bit (storedTable G c (loadInput c x (sendInput D)) x) u i)
  cases u <;> cases i <;>
    simp only [liftSeat,colorGate,MarkBit,RunBits,(bit_literal _ _).1,cell_gate] <;> rfl

theorem link_gate (i j : ActiveSeat G c x D) :
    RunBits (bitInput D) (linkGate G c x (liftSeat i) (liftSeat j)) = true ↔
      (portHost G c (loadInput c x (sendInput D)) x).binary () i j := by
  apply Iff.trans _ (edge_bit (storedTable G c (loadInput c x (sendInput D)) x) i j)
  cases i <;> cases j <;>
    simp only [liftSeat,linkGate,EdgeBit,RunBits,(bit_literal _ _).1,cell_gate,
      decide_eq_true_eq,Subtype.ext_iff] <;> rfl

theorem origin_gate (y : Fin m) (i : ActiveSeat G c x D) :
    RunBits (bitInput D) (originGate G y (liftSeat i)) = true ↔
      portPoint G c (loadInput c x (sendInput D)) x y = i := by
  cases i <;> simp [originGate,liftSeat,(bit_literal _ _).1,portPoint,Subtype.ext_iff]

end SparseFO
