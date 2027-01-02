module
public import SparseFO.ForgePorts

@[expose] public section
open Function Finset
namespace SparseFO


variable {I : Type} {x y : List I}

def BinJob.append (a : BinJob x) (b : BinJob y) : BinJob (x ++ y) :=
  a.read (f := fun l => l ++ y) fun l =>
    (BinJob.list id (fun i => .save i) l).pair b (fun r t => r ++ t)
      |>.change (by simp)

def tagMap (I : Type) [Fintype I] [Encodable I] {A : Type} (g : I → A) :
    BinJob ((dictionary I).map g) :=
  (BinJob.dict I).read (f := List.map g) (BinJob.list g fun i => .save (g i))

variable {L : ℕ → Type} (G : SchemeData L) [SchemeWiring G] [Fintype (L 0)] [Encodable (L 0)]

def labelJob : BinJob (labelList G) :=
  let start : BinJob ([.base,.marker] : List (SchemeColors G)) := .save _
  ((((start.append (tagMap G.labels Tag.left)).append (tagMap G.labels Tag.right)).append
    (tagMap (G.tags ⊕ G.marks) Tag.data)).append (tagMap (L 0) Tag.truth))

variable [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] (c : SymbolIndex L)

def colorRows : Molds (Prog.onAll (labelList G) fun u => seatLoop G (colorProg G c u)) :=
  (labelJob G).feed (f := fun v => Prog.onAll v fun u => seatLoop G (colorProg G c u)) fun v =>
    Molds.all (fun u => seatLoop G (colorProg G c u))
      (fun u => forgeLoop G _ (forgeColor G c u)) v

def pageTree (k : ℕ) : Molds (pageProg G c k) :=
  .op .cat (.op .cat (.op .cat (.op .cat
    (.op .cat (.lit (k+1)) (.flag false)) (forgeLoop G _ (forgeSeat G c))) (colorRows G c))
    (forgeLoop G _ (forgeLinks G c))) (.collect .size (forgeOrigins G))

end SparseFO
