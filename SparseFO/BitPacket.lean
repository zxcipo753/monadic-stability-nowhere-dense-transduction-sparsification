module
public import SparseFO.BitCursor

@[expose] public section
open Function Finset
namespace SparseFO
variable {m d : ℕ}

def tupleDigits (v : Fin d → Fin m) (i : Fin (d*(m.log2+1))) :=
  let j := finProdFinEquiv.symm i
  (v j.1).val.testBit j.2

def tupleStream : List (Fin d → Fin m) → List Bool
  | [] => [false]
  | v::l => true :: (List.ofFn (tupleDigits v) ++ tupleStream l)

def packet : RelationData m d → List Bool
  | .dense f => true :: List.ofFn f
  | .listed l _ => false :: tupleStream l

def passRows (width : ℕ) (p : Cursor) : ℕ → Cursor
  | 0 => .advance p
  | k+1 => .branch (advanceBy width (passRows width p k)) p

def passPacket (m d : ℕ) (p : Cursor) :=
  Cursor.branch (advanceBy (m^d) p) (passRows (d*(m.log2+1)) p (m^d))

theorem branch_yes (p q : Cursor) (s : List Bool) :
    (cursorRun (.branch p q) (true::s)).1 = (cursorRun p s).1 := by rw [cursorRun]; rfl

theorem branch_no (p q : Cursor) (s : List Bool) :
    (cursorRun (.branch p q) (false::s)).1 = (cursorRun q s).1 := by rw [cursorRun]; rfl

theorem pass_rows (p : Cursor) (l : List (Fin d → Fin m)) (r : List Bool)
    {k : ℕ} (h : l.length ≤ k) :
    (cursorRun (passRows (d*(m.log2+1)) p k) (tupleStream l ++ r)).1 = (cursorRun p r).1 := by
  induction l generalizing k with
  | nil => cases k <;> rw [tupleStream,passRows,cursorRun] <;> rfl
  | cons v l ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      rw [tupleStream,passRows,List.cons_append,List.append_assoc,branch_yes]
      have t := advance_prefix (List.ofFn (tupleDigits v)) (tupleStream l ++ r)
        (passRows (d*(m.log2+1)) p k)
      rw [List.length_ofFn] at t
      exact t.trans (ih (by simpa using h))

theorem pass_packet (p : Cursor) (D : RelationData m d) (r : List Bool) :
    (cursorRun (passPacket m d p) (packet D ++ r)).1 = (cursorRun p r).1 := by
  cases D with
  | dense f =>
    rw [packet,List.cons_append,passPacket,branch_yes]
    simpa only [List.length_ofFn] using advance_prefix (List.ofFn f) r p
  | listed l h =>
    rw [packet,List.cons_append,passPacket,branch_no]
    apply pass_rows
    have t := List.Nodup.length_le_card h
    simpa using t

theorem pass_size (w k : ℕ) (p : Cursor) :
    cursorSize (passRows w p k) = (k+1)*(cursorSize p+1)+k*w := by
  induction k with
  | zero => simp [passRows,cursorSize]
  | succ k ih => rw [passRows,cursorSize,advance_size,ih]; ring

end SparseFO
