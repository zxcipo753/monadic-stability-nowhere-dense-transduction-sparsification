module
public import SparseFO.ForgeRegisters
public import SparseFO.FeedCode

@[expose] public section
open Function Finset
namespace SparseFO


variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
  (c : SymbolIndex L)

def formulaTree : (p : FormulaCode) → (f : ℕ → Prog) → (∀ i, Molds (f i)) →
    Molds (formulaProg c (.lit 0) p f)
  | .eq i j,_,a => .op .eq (a i) (a j)
  | .rel r l,f,a => relationTree c r l f a
  | .neg p,f,a => (formulaTree p f a).compl
  | .both p q,f,a => (formulaTree p f a).both (formulaTree q f a)
  | .bind _ _ p,f,a => formulaTree p (extendRegs (.lit 0) f)
    (fun | 0 => .lit 0 | i+1 => a i)
  | .ex p,f,a => (Molds.collect .size (formulaTree p (bindRegs f) (raiseReg f a))).any

def guardTree (G : SchemeData L) [SchemeWiring G]
    [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)] :
    Molds (testProg c (generatedCheck c G)) :=
  (feedCheck c G).feed (f := testProg c) fun p => formulaTree c p (fun _ => .lit 0) (fun _ => .lit 0)

def markerTree (L : ℕ → Type) [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    [Fintype (L 0)] [Encodable (L 0)] : Molds (markerProg L) :=
  .op .cat (.flag false) ((BinJob.dict (L 0)).feed (f := fun l => Prog.onAll l zeroTest)
    (fun l => Molds.all zeroTest (fun r =>
      ((BinJob.order (SymbolSet L)).map (fun e => (e ⟨0,r⟩).val)).feed
        (f := fun i => Prog.ask (k := 0) i Fin.elim0) fun i =>
        askTree i Fin.elim0 (fun j => j.elim0)) l))

end SparseFO
