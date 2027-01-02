module
public import SparseFO.CompilerSearch
public import Mathlib.Logic.Encodable.Pi

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
section

open Encodable
variable {L : ℕ → Type} [Encodable (Σ n, L n)] {P V Q W : Type}

def FromNumber (T : Type) [Encodable T] (n : ℕ) (d : T) : T := (decode n).getD d

theorem from_number {T : Type} [Encodable T] (x d : T) :
    FromNumber T (encode x) d = x := by simp [FromNumber,encodek]

def AlwaysFO (L : ℕ → Type) (P V : Type) : RealFO L P V :=
  .allOf (I := Empty) Empty.elim

def DecodeRel (L : ℕ → Type) [Encodable (Σ n, L n)] (P V : Type) [Encodable V]
    (a b : ℕ) : RealFO L P V :=
  match (decode a : Option (Σ n, L n)) with
  | some ⟨k,r⟩ => match (decode b : Option (Fin k → V)) with
    | some f => .atom r f
    | none => AlwaysFO L P V
  | none => AlwaysFO L P V

/-- A total parser. Numeric relation, mark and variable names must decode
at the indicated types. The two binder cases represent marks and blocks. -/
def DecodeTest (L : ℕ → Type) [Encodable (Σ n, L n)] (P : Type) [Encodable P] :
    (V : Type) → [Encodable V] → FormulaCode → RealFO L P V
  | V,_,.eq i j => match (decode i : Option V),(decode j : Option V) with
    | some x,some y => .eq x y
    | _,_ => AlwaysFO L P V
  | V,_,.rel i l => DecodeRel L P V i (l.headD 0)
  | V,_,.bind 0 l _ => match (decode (l.headD 0) : Option (P × V)) with
    | some (a,b) => .mark a b
    | none => AlwaysFO L P V
  | V,_,.bind (k+1) _ t => .ex (I := Fin k) (DecodeTest L P (Fin k ⊕ V) t)
  | V,_,.ex _ => AlwaysFO L P V
  | V,_,.neg p => .neg (DecodeTest L P V p)
  | V,_,.both p q => .conj (DecodeTest L P V p) (DecodeTest L P V q)

def TestNumber (L : ℕ → Type) [Encodable (Σ n, L n)] (P V : Type) [Encodable P] [Encodable V]
    (n : ℕ) : RealFO L P V := DecodeTest L P V (FromNumber _ n (.eq 0 0))

def NumberAll {I : Type} (f : I → FormulaCode) : List I → FormulaCode
  | [] => .ex (.eq 0 0)
  | i::l => .both (f i) (NumberAll f l)

theorem number_all {I X : Type} [Encodable P] [Encodable V] (D : StructureOn L X)
    (f : I → FormulaCode) (l : List I) (M : P → Finset X) (a : V → X) :
    RealSat D (DecodeTest L P V (NumberAll f l)) M a ↔
    ∀ i ∈ l, RealSat D (DecodeTest L P V (f i)) M a := by
  induction l with
  | nil => simp [NumberAll,DecodeTest,AlwaysFO,RealSat]
  | cons i l ih => simp only [NumberAll,DecodeTest,RealSat,ih]; simp

end
end SparseFO
