module
public import SparseFO.FeedArrows

@[expose] public section
open Function Finset
namespace SparseFO


open Encodable

def formLine (d : ℕ) (x : Option FormData) :=
  match x with
  | some (0,i,j,_) => some (FormulaCode.eq i j)
  | some (1,i,_,l) => some (FormulaCode.rel i l)
  | some (2,i,j,l) => (FormRead d j).map (FormulaCode.bind i l)
  | some (3,i,_,_) => (FormRead d i).map FormulaCode.neg
  | some (4,i,j,_) => (FormRead d i).bind fun p => (FormRead d j).map (FormulaCode.both p)
  | some (5,i,_,_) => (FormRead d i).map FormulaCode.ex
  | _ => none

theorem read_line (d n : ℕ) : formLine d (decode n) = FormRead (d+1) n := by
  rw [FormRead]
  rfl

def feedFormula : (d n : ℕ) → BinJob (FormRead d n)
  | 0,_ => .save none
  | d+1,n => BinJob.change ((readKey FormData n).read (f := formLine d) fun
    | some (0,i,j,_) => .save (some (FormulaCode.eq i j))
    | some (1,i,_,l) => .save (some (FormulaCode.rel i l))
    | some (2,i,j,l) => (feedFormula d j).map (Option.map (FormulaCode.bind i l))
    | some (3,i,_,_) => (feedFormula d i).map (Option.map FormulaCode.neg)
    | some (4,i,j,_) => (feedFormula d i).pair (feedFormula d j)
        (fun a b => a.bind fun p => b.map (FormulaCode.both p))
    | some (5,i,_,_) => (feedFormula d i).map (Option.map FormulaCode.ex)
    | some (_+6,_,_,_) => .save none
    | none => .save none) (read_line d n)

instance readFormCode : ReadableKey FormulaCode where
  parse n := (readKey (ℕ × ℕ) n).read (f := fun v => v.bind fun z => FormRead z.1 z.2) fun
    | none => .save none
    | some z => feedFormula z.1 z.2

def feedWritten (L : ℕ → Type) [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    (t u b n : ℕ) : BinJob (decode (α := WrittenData L t u b) n) :=
  readKey _ n

end SparseFO
