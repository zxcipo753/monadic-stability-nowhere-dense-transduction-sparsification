module
public import SparseFO.PrintedPlans

@[expose] public section
open Function Finset
namespace SparseFO

/-- A sequential pass has no random input access. Each advance or fork
reads a single bit and moves one place to the right. -/
inductive Cursor where
  | stop (bit : Bool)
  | advance (p : Cursor)
  | branch (yes no : Cursor)

def cursorRun : Cursor → List Bool → Bool × ℕ
  | .stop b,_ => (b,0)
  | .advance p,l =>
    let t := cursorRun p l.tail
    (t.1,t.2+1)
  | .branch p q,l =>
    let t := if l.headD false then cursorRun p l.tail else cursorRun q l.tail
    (t.1,t.2+1)

def cursorSize : Cursor → ℕ
  | .stop _ => 1
  | .advance p => cursorSize p+1
  | .branch p q => cursorSize p+cursorSize q+1

def advanceBy : ℕ → Cursor → Cursor
  | 0,p => p
  | k+1,p => .advance (advanceBy k p)

def bitAt (j : ℕ) := advanceBy j (.branch (.stop true) (.stop false))

theorem cursor_size (p : Cursor) (l : List Bool) :
    (cursorRun p l).2+1 ≤ cursorSize p := by
  induction p generalizing l with
  | stop => simp [cursorRun,cursorSize]
  | advance p ih =>
    simp only [cursorRun,cursorSize]
    exact Nat.succ_le_succ (ih _)
  | branch p q ih jh =>
    simp only [cursorRun,cursorSize]
    split
    · exact Nat.succ_le_succ ((ih _).trans (Nat.le_add_right _ _))
    exact Nat.succ_le_succ ((jh _).trans (Nat.le_add_left _ _))

theorem advance_size (k : ℕ) (p : Cursor) : cursorSize (advanceBy k p) = cursorSize p+k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [advanceBy,cursorSize,ih]; omega

theorem advance_read (k : ℕ) (p : Cursor) (l : List Bool) :
    (cursorRun (advanceBy k p) l).1 = (cursorRun p (l.drop k)).1 := by
  induction k generalizing l with
  | zero => simp [advanceBy]
  | succ k ih =>
    rw [advanceBy,cursorRun,ih,← List.drop_one,List.drop_drop,Nat.add_comm 1]

theorem advance_prefix (l r : List Bool) (p : Cursor) :
    (cursorRun (advanceBy l.length p) (l++r)).1 = (cursorRun p r).1 := by
  rw [advance_read,List.drop_left]

theorem bit_at {k : ℕ} (f : Fin k → Bool) (j : Fin k) (r : List Bool) :
    (cursorRun (bitAt j) (List.ofFn f++r)).1 = f j := by
  have e : (List.ofFn f++r)[j.val]? = some (f j) := by
    rw [List.getElem?_append_left (by simp)]
    simp
  rw [bitAt,advance_read,cursorRun,List.headD_eq_head?_getD,List.head?_drop,e]
  cases f j <;> rfl

theorem bit_at_size (j : ℕ) : cursorSize (bitAt j) = 3+j := by
  rw [bitAt,advance_size]; rfl

end SparseFO
