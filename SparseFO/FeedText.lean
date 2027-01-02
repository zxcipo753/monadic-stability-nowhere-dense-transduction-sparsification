module
public import SparseFO.FeedFormula

@[expose] public section
open Function Finset
namespace SparseFO


variable (U B : Type) [Encodable U] [Encodable B] [ReadableKey U] [ReadableKey B]

def feedText : (n : ℕ) → (p : FormulaCode) → BinJob (TextOf U B n p)
  | n,.eq i j => (readKey (Fin (n+1)) i).pair (readKey (Fin (n+1)) j)
      (fun x y => Sentence.eq (U := U) (B := B) (N := Empty) (x.getD 0) (y.getD 0))
  | n,.rel i _ => (readKey (U × Fin (n+1)) i).map fun z =>
    (match z with
    | some (u,x) => .unary u x
    | none => .eq 0 0 : Sentence U B Empty (n+1))
  | n,.bind i _ _ => (readKey (B × Fin (n+1) × Fin (n+1)) i).map fun z =>
    (match z with
    | some (b,x,y) => .binary b x y
    | none => .eq 0 0 : Sentence U B Empty (n+1))
  | n,.neg p => (feedText n p).map Sentence.neg
  | n,.both p q => (feedText n p).pair (feedText n q) Sentence.conj
  | n,.ex p => (feedText (n+1) p).map Sentence.ex

def textFamily {L : ℕ → Type} [Fintype (PositiveSymbols L)] (p : PositiveSymbols L → FormulaCode) :
    BinJob (fun j : PositiveSymbols L => TextOf U B j.1 (p j)) :=
  BinJob.cells (v := fun j : PositiveSymbols L => TextOf U B j.1 (p j))
    fun j => feedText U B j.1 (p j)

end SparseFO
