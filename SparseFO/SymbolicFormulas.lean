module
public import SparseFO.SymbolicGates

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    (c : SymbolIndex L) {m : ℕ}

def reqKey (r : ℕ) (u : List (Fin m)) (k : TapeKey L m) : Request L m :=
  if c k.1 = r ∧ List.ofFn k.2 = u then reqField k.1 k.2
    else reqLit false

def reqRelation (r : ℕ) (u : List (Fin m)) := reqAny (reqKey c r u) (inputKeys L m)

variable (x : Fin m)


def reqFormula : FormulaCode → List (Fin m) → Request L m
  | .eq i j,v => reqLit (decide (Lookup x v i = Lookup x v j))
  | .rel r l,v => reqRelation c r (ArgsAt x v l)
  | .neg p,v => .neg (reqFormula p v)
  | .both p q,v => .both (reqFormula p v) (reqFormula q v)
  | .bind _ _ p,v => reqFormula p (x::v)
  | .ex p,v => reqAny (fun y => reqFormula p (y::v)) (List.finRange m)


theorem down_key (r : ℕ) (u : List (Fin m)) (k : TapeKey L m) :
    wireDown (reqKey c r u k) = serialKeyGate c r u k := by
  unfold reqKey serialKeyGate
  split
  · exact down_field _ _
  exact down_lit _

theorem down_relation (r : ℕ) (u : List (Fin m)) :
    wireDown (reqRelation c r u) = serialRelationGate c r u := by
  simp only [reqRelation,serialRelationGate,down_any,down_key]

theorem down_formula (p : FormulaCode) (v : List (Fin m)) :
    wireDown (reqFormula c x p v) = serialFormulaGate c x p v := by
  induction p generalizing v with
  | eq => exact down_lit _
  | rel => exact down_relation _ _ _
  | bind _ _ _ ih => exact ih _
  | neg _ ih => simp only [reqFormula,wireDown,serialFormulaGate,ih]
  | both _ _ ih jh => simp only [reqFormula,wireDown,serialFormulaGate,ih,jh]
  | ex _ ih => simp only [reqFormula,down_any,serialFormulaGate,ih]

end SparseFO
