module
public import SparseFO.WordCells
public import SparseFO.BitPorts

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    (G : SchemeData L) [SchemeWiring G] (c : SymbolIndex L) {m : ℕ} {v : List ℕ}
    (x : Fin m) (D : InputFamily L m)

abbrev SeatExpr (G : SchemeData L) := Vertex G.labels Prog

inductive SeatEval (d : BitFiles) (v : List ℕ) : SeatExpr G → Seat G m → Prop where
  | marker : SeatEval d v .marker .marker
  | base {p : Prog} {i : RowId G m} (h : p.eval m d v = tallyBits i.val) :
    SeatEval d v (.base p) (.base i)
  | left {p : Prog} {i : RowId G m} (b : G.labels) (h : p.eval m d v = tallyBits i.val) :
    SeatEval d v (.left b p) (.left b i)
  | right {p : Prog} {i : RowId G m} (b : G.labels) (h : p.eval m d v = tallyBits i.val) :
    SeatEval d v (.right b p) (.right b i)

def shiftSeat : SeatExpr G → SeatExpr G
  | .marker => .marker
  | .base p => .base (p.shift 0)
  | .left b p => .left b (p.shift 0)
  | .right b p => .right b (p.shift 0)

omit [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] in
theorem shift_seat {p : SeatExpr G} {i : Seat G m} {d : BitFiles}
    (h : SeatEval G d v p i) (n : ℕ) : SeatEval G d (n::v) (shiftSeat G p) i := by
  cases h with
  | marker => exact .marker
  | base h => exact .base ((shift_zero n _).trans h)
  | left b h => exact .left b ((shift_zero n _).trans h)
  | right b h => exact .right b ((shift_zero n _).trans h)

def seatProg : SeatExpr G → Prog
  | .marker => Prog.flag true
  | .base p | .left _ p | .right _ p => keepProg G c p

def colorProg : SchemeColors G → SeatExpr G → Prog
  | .base,.base _ | .marker,.marker => Prog.flag true
  | .left b,.left t _ | .right b,.right t _ => Prog.flag (decide (b=t))
  | .data u,.base p => tagDispatch G p fun i => cellProg G c (.mark i u) p p
  | .truth r,.marker =>
    let p := diagNumber G (.lit 0)
    cellProg G c (.truth r) p p
  | _,_ => Prog.flag false

def linkProg : SeatExpr G → SeatExpr G → Prog
  | .base p,.left _ q | .base p,.right _ q => .op .eq p q
  | .left _ q,.base p | .right _ q,.base p => .op .eq p q
  | .left b p,.right t q | .right t q,.left b p =>
    (Prog.flag (decide (b=t))).andAlso (pairProg G c p q (fun i j => .edge i j b))
  | _,_ => Prog.flag false

def originProg (y : Prog) : SeatExpr G → Prog
  | .base p => .op .eq (diagNumber G y) p
  | _ => Prog.flag false

variable {p q : SeatExpr G} {i j : Seat G m}

theorem seat_prog (e : x.val = 0) (h : SeatEval G (dataFiles D) v p i) :
    (seatProg G c p).eval m (dataFiles D) v = [RunBits (bitInput D) (seatGate G c x i)] := by
  cases h with
  | marker => rfl
  | base h | left _ h | right _ h => rw [seatProg,keep_prog G c x D e h,seatGate,keep_gate]

theorem color_prog (e : x.val = 0) (h : SeatEval G (dataFiles D) v p i) (u : SchemeColors G) :
    (colorProg G c u p).eval m (dataFiles D) v = [RunBits (bitInput D) (colorGate G c x u i)] := by
  have a : (Prog.lit 0).eval m (dataFiles D) v = tallyBits x.val := by rw [e]; rfl
  cases h <;> cases u <;>
    simp only [colorProg,colorGate,prog_flag,(bit_literal _ _).1,RunBits]
  · rw [cell_prog G c x D e (diag_number G a) (diag_number G a),cell_gate]
  rename_i r k b t
  rw [cell_gate]
  exact tag_dispatch G b _
    (fun i => rowArray G c (loadInput c x (sendInput D)) x (.mark i t) k k)
      (fun _ => cell_prog G c x D e b b _)

theorem eq_prog {n : ℕ} {a b : Prog} {s t : Fin n} {d : BitFiles}
    (u : a.eval m d v = tallyBits s.val) (w : b.eval m d v = tallyBits t.val) :
    (Prog.op .eq a b).eval m d v = [decide (s=t)] := by
  rw [Prog.eval,u,w,wordValue,tally_length,tally_length]; rfl

theorem link_prog (e : x.val = 0) (h : SeatEval G (dataFiles D) v p i)
    (g : SeatEval G (dataFiles D) v q j) :
    (linkProg G c p q).eval m (dataFiles D) v = [RunBits (bitInput D) (linkGate G c x i j)] := by
  cases h <;> cases g <;>
    simp only [linkProg,linkGate,prog_flag,(bit_literal _ _).1,RunBits] <;>
      try exact eq_prog (by assumption) (by assumption)
  all_goals
    rw [Prog.andAlso,Prog.eval,prog_flag,cell_gate]
    rw [pair_prog G c x D e (by assumption) (by assumption)]
    rfl

theorem origin_prog {r : Prog} {y : Fin m} (a : r.eval m (dataFiles D) v = tallyBits y.val)
    (h : SeatEval G (dataFiles D) v p i) :
    (originProg G r p).eval m (dataFiles D) v = [RunBits (bitInput D) (originGate G y i)] := by
  cases h with
  | base b => rw [originProg,originGate,(bit_literal _ _).1,eq_prog (diag_number G a) b]
  | _ => rfl

end SparseFO
