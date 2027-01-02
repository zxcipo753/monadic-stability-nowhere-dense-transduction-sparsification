module
public import SparseFO.BitPacket

@[expose] public section
open Function Finset
namespace SparseFO
variable {m d : ℕ}

def readSlot (w : ℕ) (p : Cursor) : ℕ → Cursor
  | 0 => .branch p (.stop false)
  | k+1 => .branch (advanceBy w (readSlot w p k)) (.stop false)

def digitReader : Option (Fin d × Fin (m.log2+1)) → Cursor
  | none => .stop true
  | some j => bitAt (finProdFinEquiv j)

def packetReader : FieldBit m d → Cursor
  | .inl _ => bitAt 0
  | .inr (i,a) => .branch (bitAt i.val) (readSlot (d*(m.log2+1)) (digitReader (m := m) a) i.val)

def valueAt (a : Option (Fin d × Fin (m.log2+1))) : Option (Fin d → Fin m) → Bool
  | none => false
  | some v => match a with
    | none => true
    | some j => (v j.1).val.testBit j.2

theorem read_slot (a : Option (Fin d × Fin (m.log2+1))) (l : List (Fin d → Fin m))
    (r : List Bool) (k : ℕ) :
    (cursorRun (readSlot (d*(m.log2+1)) (digitReader (m := m) a) k)
      (tupleStream l ++ r)).1 = valueAt a l[k]? := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => rw [tupleStream,readSlot,List.cons_append,branch_no]; rfl
    | cons v l =>
      rw [tupleStream,readSlot,List.cons_append,branch_yes,List.append_assoc]
      cases a with
      | none => rfl
      | some j =>
        rw [digitReader,bit_at,tupleDigits]
        simp [valueAt]
  | succ k ih =>
    cases l with
    | nil => rw [tupleStream,readSlot,List.cons_append,branch_no]; rfl
    | cons v l =>
      rw [tupleStream,readSlot,List.cons_append,branch_yes,List.append_assoc]
      have t := advance_prefix (List.ofFn (tupleDigits v)) (tupleStream l ++ r)
        (readSlot (d*(m.log2+1)) (digitReader (m := m) a) k)
      rw [List.length_ofFn] at t
      exact t.trans (ih l)

theorem packet_reader (D : RelationData m d) (a : FieldBit m d) (r : List Bool) :
    (cursorRun (packetReader a) (packet D ++ r)).1 = fieldBits D a := by
  rcases a with _|⟨i,a⟩
  · cases D <;> rfl
  cases D with
  | dense f =>
    rw [packetReader,packet,List.cons_append,branch_yes,bit_at]; rfl
  | listed l h =>
    rw [packetReader,packet,List.cons_append,branch_no,read_slot,fieldBits]
    cases l[i.val]? <;> cases a <;> rfl

theorem slot_size (p : Cursor) (w k : ℕ) :
    cursorSize (readSlot w p k) = cursorSize p+2+k*(w+2) := by
  induction k with
  | zero => simp [readSlot,cursorSize]
  | succ k ih => rw [readSlot,cursorSize,advance_size,ih,cursorSize]; ring

theorem packet_size (a : FieldBit m d) :
    cursorSize (packetReader a) ≤ 10 + m^d + d*(m.log2+1) + m^d*(d*(m.log2+1)+2) := by
  rcases a with _|⟨i,a⟩
  · rw [packetReader,bit_at_size]; omega
  have t : cursorSize (digitReader (m := m) a) ≤ 3+d*(m.log2+1) := by
    cases a with
    | none => rw [digitReader,cursorSize]; omega
    | some j => rw [digitReader,bit_at_size]; exact Nat.add_le_add_left (Fin.isLt _).le _
  rw [packetReader,cursorSize,bit_at_size,slot_size]
  have := Nat.mul_le_mul_right (d*(m.log2+1)+2) i.isLt.le
  omega

end SparseFO
