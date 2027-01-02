module
public import SparseFO.Feed

@[expose] public section
open Function Finset
namespace SparseFO


open Encodable
variable {I V : Type}

def joinCodes (f : I → FormulaCode) (p : ∀ i, BinJob (f i)) :
    (l : List I) → BinJob (CodeAll f l)
  | [] => .save (FormulaCode.eq 0 0)
  | i::l => (p i).pair (joinCodes f p l) FormulaCode.both

def emitBlock {p : FormulaCode} (z : BinJob p) :
    (n : ℕ) → BinJob (QuantifyBlock n p)
  | 0 => z
  | n+1 => (emitBlock z n).map FormulaCode.ex

def listedCodes [Fintype I] [Encodable I] (f : I → FormulaCode)
    (p : ∀ i, BinJob (f i)) :
    BinJob (CodeAll f ((List.finRange (Fintype.card I)).map fintypeEquivFin.symm)) :=
  (BinJob.order I).read
    (f := fun e => CodeAll f ((List.finRange (Fintype.card I)).map e.symm)) fun e =>
      (BinJob.list e.symm (fun j => .save (e.symm j)) (List.finRange (Fintype.card I))).read
        (f := CodeAll f) (joinCodes f p)

def numberJob (I : Type) [Fintype I] [Encodable I] (f : V → ℕ)
    (g : ∀ i, BinJob (f i)) : ∀ i : I ⊕ V, BinJob (NumberBlock f i)
  | .inl j => (BinJob.order I).map (fun e => (e j).val)
  | .inr j => (g j).map (Fintype.card I + ·)

def markedCode (a : ℕ) (l : List ℕ) := FormulaCode.neg
  (CodeAll (fun k => .neg (.eq a k)) l)

def codeMarkJob (a : ℕ) (l : List ℕ) : BinJob (markedCode a l) :=
  (joinCodes (fun k => .neg (.eq a k)) (fun k =>
    (BinJob.save (FormulaCode.eq a k)).map FormulaCode.neg) l).map FormulaCode.neg

end SparseFO
