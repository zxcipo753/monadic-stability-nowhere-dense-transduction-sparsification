module
public import SparseFO.ForgeCells

@[expose] public section
open Function Finset
namespace SparseFO


variable {L : ℕ → Type} (G : SchemeData L) [SchemeWiring G]
  [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] (c : SymbolIndex L)

def forgeColor : ∀ u x, Molds (colorProg G c u x)
  | .base,.base _ | .marker,.marker => .flag true
  | .left b,.left t _ | .right b,.right t _ => .flag (decide (b=t))
  | .data u,.base p => forgeTag G (repeatTree p) (fun i => cellProg G c (.mark i u) p p)
      fun i => forgeCell G c (repeatTree p) (repeatTree p) (.mark i u)
  | .truth r,.marker =>
    forgeCell G c (forgeDiag G (.lit 0)) (forgeDiag G (.lit 0)) (.truth r)
  | .base,.marker => .flag false
  | .base,.left _ _ => .flag false
  | .base,.right _ _ => .flag false
  | .marker,.base _ => .flag false
  | .marker,.left _ _ => .flag false
  | .marker,.right _ _ => .flag false
  | .left _,.base _ => .flag false
  | .left _,.marker => .flag false
  | .left _,.right _ _ => .flag false
  | .right _,.base _ => .flag false
  | .right _,.marker => .flag false
  | .right _,.left _ _ => .flag false
  | .truth _,.base _ => .flag false
  | .truth _,.left _ _ => .flag false
  | .truth _,.right _ _ => .flag false
  | .data _,.marker => .flag false
  | .data _,.left _ _ => .flag false
  | .data _,.right _ _ => .flag false

def forgeLink : ∀ x y, Molds (linkProg G c x y)
  | .base p,.left _ q | .base p,.right _ q => .op .eq (repeatTree p) (repeatTree q)
  | .left _ q,.base p | .right _ q,.base p => .op .eq (repeatTree p) (repeatTree q)
  | .left b p,.right t q | .right t q,.left b p =>
    (Molds.flag (decide (b=t))).both (forgePair G c (repeatTree p) (repeatTree q)
      (fun i j => .edge i j b))
  | .base _,.base _ => .flag false
  | .base _,.marker => .flag false
  | .marker,.base _ => .flag false
  | .marker,.marker => .flag false
  | .marker,.left _ _ => .flag false
  | .marker,.right _ _ => .flag false
  | .left _ _,.marker => .flag false
  | .left _ _,.left _ _ => .flag false
  | .right _ _,.marker => .flag false
  | .right _ _,.right _ _ => .flag false

def forgeOrigin (y : Prog) : ∀ x, Molds (originProg G y x)
  | .base p => .op .eq (forgeDiag G (repeatTree y)) (repeatTree p)
  | .marker | .left _ _ | .right _ _ => .flag false

def portList (v : Prog) : BinJob (allPorts G.labels v) :=
  (BinJob.order G.labels).read
    (f := fun e => Vertex.base v :: (List.ofFn fun i => Vertex.left (e.symm i) v) ++
      (List.ofFn fun i => Vertex.right (e.symm i) v)) fun e =>
    let l := BinJob.line (fun i => Vertex.left (e.symm i) v) (fun _ => .save _)
    let r := BinJob.line (fun i => Vertex.right (e.symm i) v) (fun _ => .save _)
    l.pair r fun x y => Vertex.base v :: x ++ y

def portTrees (f : SeatExpr G → Prog) (a : ∀ i, Molds (f i)) :
    Molds (Prog.onAll (allPorts G.labels (Prog.arg 0)) f) :=
  (portList G (.arg 0)).feed (f := fun l => Prog.onAll l f) (Molds.all f a)

def forgeLoop (f : SeatExpr G → Prog) (a : ∀ i, Molds (f i)) : Molds (seatLoop G f) :=
  .op .cat (a .marker) (.collect (forgeCount G) (portTrees G f a))

def forgeLinks (p : SeatExpr G) : Molds (linkLoop G c p) :=
  .op .cat (forgeLink G c p .marker)
    (.collect (forgeCount G) (portTrees G _ (forgeLink G c (shiftSeat G p))))

def forgeOrigins : Molds (originLoop G) :=
  .op .cat (.flag false) (.collect (forgeCount G) (portTrees G _ (forgeOrigin G (.arg 1))))

end SparseFO
