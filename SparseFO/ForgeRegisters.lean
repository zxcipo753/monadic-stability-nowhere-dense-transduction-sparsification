module
public import SparseFO.Forge

@[expose] public section
open Function Finset
namespace SparseFO


variable {k : ℕ}

def shiftTree : (p : Prog) → (k : ℕ) → Molds (p.shift k)
  | .lit n,_ => .lit n
  | .arg i,k => .arg (if i < k then i else i+1)
  | .size,_ => .size
  | .op o p q,k => .op o (shiftTree p k) (shiftTree q k)
  | .branch t p q,k => .branch (shiftTree t k) (shiftTree p k) (shiftTree q k)
  | .collect p q,k => .collect (shiftTree p k) (shiftTree q (k+1))

def raiseReg (f : ℕ → Prog) (a : ∀ j, Molds (f j)) :
    ∀ i, Molds (bindRegs f i)
  | 0 => .arg 0
  | i+1 => (a i).run (f := fun p => p.shift 0) fun p => shiftTree p 0

def rankTree (r : Fin k → Prog) (a : ∀ i, Molds (r i)) : Molds (Prog.rankOf r) :=
  Molds.all (fun j : Fin k => .op .times (r j.rev) (Prog.toPower j.val)) (fun j => .op .times (a j.rev) (.power j.val)) (List.finRange k)

def tupleTree (r : Fin k → Prog) (a : ∀ i, Molds (r i)) : Molds (Prog.printTuple r) :=
  Molds.all _ (fun j => .op .cat (a j) (.flag false)) (List.finRange k)

def askTree (i : ℕ) (r : Fin k → Prog) (a : ∀ j, Molds (r j)) : Molds (Prog.ask i r) :=
  (.op .cat (.op .dense (.lit i) (rankTree r a))
    (.op .listed (.lit i) (tupleTree r a)) : Molds _).any

variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
  (c : SymbolIndex L)

def symbolTree (r : ℕ) (l : List ℕ) (f : ℕ → Prog) (a : ∀ i, Molds (f i)) (s : SymbolSet L) :
    Molds (askSymbol c r l f s) := by
  unfold askSymbol
  split
  · next h =>
    let v := fun i : Fin s.1 => f (l.get ⟨i.val,by rw [h.2]; exact i.isLt⟩)
    exact ((BinJob.order (SymbolSet L)).map (fun e => (e s).val)).feed
      (f := fun j => Prog.ask j v) fun j => askTree j v fun _ => a _
  exact .flag false

def relationTree (r : ℕ) (l : List ℕ) (f : ℕ → Prog) (a : ∀ i, Molds (f i)) :
    Molds (askRelation c r l f) :=
  ((BinJob.dict (SymbolSet L)).feed (f := fun v => Prog.onAll v (askSymbol c r l f))
    (fun v => Molds.all _ (symbolTree c r l f a) v)).any

end SparseFO
