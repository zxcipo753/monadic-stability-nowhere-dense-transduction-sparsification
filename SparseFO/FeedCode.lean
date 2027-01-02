module
public import SparseFO.FeedBlocks

@[expose] public section
open Function Finset
namespace SparseFO


open Encodable
variable {L : ℕ → Type} (c : SymbolIndex L)

/-- The interpreter traverses the expanded test. Calls under substitution
resolve the requested register in the enclosing environment. A block
emits one quantifier per new register. -/
def copyWires : {P V : Type} → {p : RealFO L P V} → (d : Wiring p) →
    (m : P → List ℕ) → (f : V → ℕ) →
    (∀ j, BinJob (m j)) → (∀ j, BinJob (f j)) → BinJob (WiredCode c d m f)
  | _,_,_,@Wiring.eq _ _ _ i j,_,_,_,w => (w i).pair (w j) FormulaCode.eq
  | _,_,_,@Wiring.atom _ _ _ _ r v,_,f,_,w =>
    (BinJob.line (f ∘ v) fun j => w (v j)).map (FormulaCode.rel (c ⟨_,r⟩))
  | _,_,_,@Wiring.mark _ _ _ i j,_,_,b,w =>
    ((w j).pair (b i) Prod.mk).read (f := fun z => markedCode z.1 z.2)
      fun z => codeMarkJob z.1 z.2
  | _,_,_,.neg d,m,f,b,w => (copyWires d m f b w).map FormulaCode.neg
  | _,_,_,.conj d e,m,f,b,w => (copyWires d m f b w).pair (copyWires e m f b w) FormulaCode.both
  | _,_,_,@Wiring.allOf _ _ _ J _ _ _ d,m,f,b,w =>
    listedCodes (fun j => WiredCode c (d j) m f) (fun j => copyWires (d j) m f b w)
  | _,_,_,@Wiring.ex _ _ _ J _ _ _ d,m,f,b,w =>
    emitBlock (copyWires d (fun i => (m i).map (Fintype.card J + ·)) (NumberBlock f)
      (fun i => (b i).read (f := List.map (Fintype.card J + ·)) fun l =>
        BinJob.list (Fintype.card J + ·) (fun k => .save (Fintype.card J+k)) l)
      (numberJob J f w)) (Fintype.card J)
  | _,_,_,@Wiring.subst _ _ _ _ _ g h _ d,m,f,b,w =>
    copyWires d (m ∘ g) (f ∘ h) (fun i => (b (g i)).map id) (fun j => (w (h j)).map id)

def feedCheck (G : SchemeData L) [e : SchemeWiring G]
    [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)] :
    BinJob (generatedCheck c G) :=
  copyWires c (wireOK e.data) Empty.elim Empty.elim (fun i => i.elim) (fun i => i.elim)

def feedCell (G : SchemeData L) [e : SchemeWiring G]
    (z : Cell G.tags G.marks G.labels (L 0)) :
    BinJob (generatedCells c G (generatedLayout G) z) :=
  (BinJob.order (G.slots ⊕ G.slots)).read
    (f := fun ord => WiredCode c (wireCell e.data z) Empty.elim (fun i => (ord i).val))
    fun ord => copyWires c (wireCell e.data z) Empty.elim
      (fun i => (ord i).val) (fun i => i.elim) (fun i => .save (ord i).val)

end SparseFO
