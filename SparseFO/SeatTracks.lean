module
public import SparseFO.MachineCompiler

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} {G : SchemeData L} [SchemeWiring G] {m : ℕ}

def asSeat : Seat G m → FieldAddress
  | .marker => none
  | .base i => some (i.val,none)
  | .left b i => some (i.val,some (0,(Encodable.fintypeEquivFin b).val))
  | .right b i => some (i.val,some (1,(Encodable.fintypeEquivFin b).val))

def seatTrack (i : Seat G m) := keyTrack (0,asSeat i)

theorem seat_track : Injective (seatTrack (G := G) (m := m)) := by
  intro i j h
  have t := (Prod.mk.inj (tracks_injective h)).2
  cases i <;> cases j <;> simp [asSeat,Fin.val_inj] at t ⊢ <;> tauto

def seatWidth (G : SchemeData L) [SchemeWiring G] (m : ℕ) :=
  rowTotal G m + Fintype.card G.labels + 10

theorem seat_width (i : Seat G m) : (seatTrack i).length ≤ seatWidth G m := by
  cases i with
  | left b i | right b i =>
    have := (Encodable.fintypeEquivFin b).isLt
    simp [seatTrack,keyTrack,asSeat,slotTrack,unaryTrack,seatWidth]
    omega
  | marker => simp [seatTrack,keyTrack,asSeat,slotTrack,unaryTrack,seatWidth]
  | base i => simp [seatTrack,keyTrack,asSeat,slotTrack,unaryTrack,seatWidth]; omega

abbrev PageCell (G : SchemeData L) [SchemeWiring G] (m : ℕ) := PortBit G m × Bool

def seated (i : Seat G m) : List (PageCell G m) → Bool × ℕ
  | [] => (false,1)
  | (.present j,b)::l =>
    let t := sameTrack (seatTrack i) (seatTrack j)
    let u := seated i l
    (t.1 && b || u.1,t.2+u.2+4)
  | _::l => let u := seated i l; (u.1,u.2+4)

theorem seated_iff (i : Seat G m) (l : List (PageCell G m)) :
    (seated i l).1 = true ↔ (.present i,true) ∈ l := by
  induction l with
  | nil => simp [seated]
  | cons z l ih =>
    rcases z with ⟨u,b⟩
    cases u <;> simp [seated,ih,(same_track _ _).1,seat_track.eq_iff,eq_comm (a := true)]

theorem seated_steps (i : Seat G m) (l : List (PageCell G m)) :
    (seated i l).2 ≤ l.length * (3*seatWidth G m+6) + 1 := by
  induction l with
  | nil => simp [seated]
  | cons z l ih =>
    rcases z with ⟨u,b⟩
    have h (j : Seat G m) := (same_track (seatTrack i) (seatTrack j)).2.trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (seat_width i)) 2)
    cases u with
    | present j =>
      have := h j
      simp only [seated,List.length_cons,Nat.succ_mul l.length]
      omega
    | _ => simp only [seated,List.length_cons,Nat.succ_mul l.length]; omega

end SparseFO
