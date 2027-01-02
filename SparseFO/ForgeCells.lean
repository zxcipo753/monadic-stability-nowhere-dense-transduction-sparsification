module
public import SparseFO.ForgeRows

@[expose] public section
open Function Finset
namespace SparseFO


variable {L : ℕ → Type} (G : SchemeData L) [SchemeWiring G]
  [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] (c : SymbolIndex L)

def forgeCell {p q : Prog} (a : Molds p) (b : Molds q)
    (z : Cell G.tags G.marks G.labels (L 0)) : Molds (cellProg G c z p q) :=
  (feedCell c G z).feed (f := fun v => formulaProg c (.lit 0) v (cellRegs G p q)) fun v =>
    formulaTree c v _ (forgeRegs G a b)

def forgePair {p q : Prog} (a : Molds p) (b : Molds q)
    (f : G.tags → G.tags → Cell G.tags G.marks G.labels (L 0)) :
    Molds (pairProg G c p q f) :=
  forgeTag G a (fun i => tagDispatch G q (fun j => cellProg G c (f i j) p q)) fun i =>
    forgeTag G b (fun j => cellProg G c (f i j) p q) fun j => forgeCell G c a b (f i j)

def forgeKeep {p : Prog} (a : Molds p) : Molds (keepProg G c p) :=
  (forgeTag G a (fun i => cellProg G c (.live i) p p) fun i => forgeCell G c a a (.live i)).both
    (Molds.collect (forgeCount G)
      ((Molds.op .lt (.arg 0) (shiftTree p 0)).both
        (forgePair G c (.arg 0) (shiftTree p 0) Cell.same))).any.compl

def repeatTree : (p : Prog) → Molds p
  | .lit n => .lit n
  | .arg i => .arg i
  | .size => .size
  | .op o p q => .op o (repeatTree p) (repeatTree q)
  | .branch t p q => .branch (repeatTree t) (repeatTree p) (repeatTree q)
  | .collect p q => .collect (repeatTree p) (repeatTree q)

def forgeSeat : ∀ x, Molds (seatProg G c x)
  | .marker => .flag true
  | .base p | .left _ p | .right _ p =>
    forgeKeep G c (p := p) (repeatTree p)

end SparseFO
