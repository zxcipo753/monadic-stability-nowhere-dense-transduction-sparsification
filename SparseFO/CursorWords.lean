module
public import SparseFO.BitDirectory

@[expose] public section
namespace SparseFO

/-- Prefix names 00 and 01 stop with the indicated bit. The other
two names are unary advance and binary fork. Programs are in postfix
order, so no integers or implicit jump addresses enter the file. -/
def cursorWords : Cursor → List Bool
  | .stop b => [false,b]
  | .advance p => cursorWords p ++ [true,false]
  | .branch p q => cursorWords p ++ (cursorWords q ++ [true,true])

def cursorLoad : List Bool → List Cursor → List Cursor
  | false::b::l,s => cursorLoad l (.stop b::s)
  | true::false::l,p::s => cursorLoad l (.advance p::s)
  | true::true::l,q::p::s => cursorLoad l (.branch p q::s)
  | _,s => s

theorem cursor_words (p : Cursor) : (cursorWords p).length = 2*cursorSize p := by
  induction p with
  | stop => rfl
  | advance _ ih => simp only [cursorWords,cursorSize,List.length_append,ih,List.length_cons,
      List.length_nil]; omega
  | branch _ _ ih jh => simp only [cursorWords,cursorSize,List.length_append,ih,jh,List.length_cons,
      List.length_nil]; omega

theorem cursor_load (p : Cursor) (s : List Cursor) (l : List Bool) :
    cursorLoad (cursorWords p ++ l) s = cursorLoad l (p::s) := by
  induction p generalizing s l with
  | stop => rw [cursorWords,List.cons_append,List.cons_append,List.nil_append,cursorLoad]
  | advance _ ih =>
    rw [cursorWords,List.append_assoc,ih,List.cons_append,List.cons_append,List.nil_append,cursorLoad]
  | branch _ _ ih jh =>
    rw [cursorWords,List.append_assoc,ih,List.append_assoc,jh,List.cons_append,List.cons_append,
      List.nil_append,cursorLoad]

def readCursor (bits : List Bool) :=
  (cursorLoad bits []).headD (.stop false)

theorem read_cursor (p : Cursor) : readCursor (cursorWords p) = p := by
  have t := cursor_load p [] []
  rw [List.append_nil] at t
  rw [readCursor,t]
  simp [cursorLoad]

/-- Two tape moves per consumed bit including the rewind. Charge two
bits per code node for writing, two for reading, and one stack update.
A stop emits its bit. -/
def cursorSteps (p : Cursor) (s : List Bool) :=
  2*(cursorRun (readCursor (cursorWords p)) s).2 + 1 +
    2*(cursorWords p).length + cursorSize p

theorem cursor_steps (p : Cursor) (s : List Bool) : cursorSteps p s ≤ 7*cursorSize p := by
  rw [cursorSteps,read_cursor,cursor_words]
  have := cursor_size p s
  omega

end SparseFO
