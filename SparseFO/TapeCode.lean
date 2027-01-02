module
public import SparseFO.PanelTime

@[expose] public section
open Function Finset
namespace SparseFO
variable {n k m : ℕ} {P D R : Type}

/-- Stack instructions. A saved register file is restored at the end
of each lexical bank. Rows are pushed in reverse register order. -/
inductive TapeOp (n : ℕ) (D R : Type) where
  | put (b : CellMux ℕ D) (l : List (CellMux ℕ D))
  | fetch (keys : List (Fin n × WirePort ℕ D)) (b : R) (l : List R)
  | choose (z : WirePort ℕ D)
  | enter (count : ℕ)
  | leave

abbrev ObjectTape (n : ℕ) := List (TapeOp n (PinCode n) (RomLine n))
abbrev ReadyTape (n : ℕ) := List (TapeOp n ℕ (Array Bool))
abbrev BitStore := Array (Array Bool)

def numberPort (f : P → ℕ) : WirePort P D → WirePort ℕ D
  | .fixed b => .fixed b
  | .get i j => .get (f i) j

def numberCell (f : P → ℕ) : CellMux P D → CellMux ℕ D
  | .wire t => .wire (numberPort f t)
  | .mux t p q => .mux (numberPort f t) (numberCell f p) (numberCell f q)

def numberPair (f : P → ℕ) (x : Fin n × WirePort P D) := (x.1,numberPort f x.2)

def tapeOf : {P : Type} → (P → ℕ) → PanelCode n D R P → List (TapeOp n D R)
  | _,f,.put b l => [.put (numberCell f b) (l.map (numberCell f))]
  | _,f,.fetch k b l => [.fetch (k.map (numberPair f)) b l]
  | _,f,.bank m jobs body =>
    ((List.finRange m).reverse.flatMap fun i => tapeOf f (jobs i)) ++
      [.enter m] ++ tapeOf Fin.val body ++ [.leave]
  | _,f,.mux z p q => tapeOf f p ++ tapeOf f q ++ [.choose (numberPort f z)]

def relocate : TapeOp n (PinCode n) (RomLine n) → TapeOp n ℕ (Array Bool)
  | .put b l => .put (linkCell b) (l.map linkCell)
  | .fetch k b l => .fetch (k.map namedPort) (fillRom b) (l.map fillRom)
  | .enter m => .enter m
  | .leave => .leave
  | .choose t => .choose (portLink t)

def readStore (a : BitStore) (i j : ℕ) := rowRead (a[i]?.getD #[]) j

structure TapeState where
  regs : BitStore
  stack : List (Array Bool)
  saved : List BitStore

def oneTick (s : TapeState) : TapeOp n ℕ (Array Bool) → TapeState
  | .put b l =>
    let row := rowImage (evalCell (readStore s.regs) b) (l.map (evalCell (readStore s.regs)))
    {s with stack := row::s.stack}
  | .fetch keys b l =>
    let i := minPort (readStore s.regs) keys
    let row := rowImage (rowRead b i) (l.map fun r => rowRead r i)
    {s with stack := row::s.stack}
  | .enter m => ⟨(s.stack.take m).toArray,s.stack.drop m,s.regs::s.saved⟩
  | .leave => ⟨s.saved.headD #[],s.stack,s.saved.tail⟩
  | .choose z =>
    let a := s.stack.headD #[]
    let b := s.stack.tail.headD #[]
    {s with stack := cond (portRead (readStore s.regs) z) b a :: s.stack.tail.tail}

def executeTape (p : ReadyTape n) (a : BitStore) :=
  (p.foldl oneTick ⟨a,[],[]⟩).stack.headD #[]

end SparseFO
