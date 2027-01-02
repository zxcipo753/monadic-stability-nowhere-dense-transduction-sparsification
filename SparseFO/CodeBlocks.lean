module
public import SparseFO.Refutation
public import SparseFO.Transfer
public import Mathlib.Data.List.OfFn

@[expose] public section
open Function
namespace SparseFO
variable {L : ℕ → Type} {X I : Type} {n : ℕ}

/-- A number for each relation, including its arity. -/
abbrev SymbolIndex (L : ℕ → Type) := (Σ n, L n) ↪ ℕ

def DecodedModel (c : SymbolIndex L) (H : CountModel X) : StructureOn L X :=
  fun n r v => H.pred (c ⟨n,r⟩) (List.ofFn v)

def NumberedModel (c : SymbolIndex L) (D : StructureOn L X) (x : X) : CountModel X where
  point := x
  func _ _ := x
  pred r v := ∃ n s a, c ⟨n,s⟩ = r ∧ List.ofFn a = v ∧ D n s a

theorem numbered_model (c : SymbolIndex L) (D : StructureOn L X) (x : X) :
    DecodedModel c (NumberedModel c D x) = D := by
  funext n s v
  apply propext
  constructor
  · rintro ⟨k,r,u,e,h,g⟩
    obtain ⟨rfl,t⟩ := Sigma.mk.inj (c.injective e)
    have eq := eq_of_heq t
    subst r
    have same := List.ofFn_injective h
    subst u
    exact g
  exact fun g => ⟨_,_,_,rfl,rfl,g⟩

def CodeAll (f : I → FormulaCode) : List I → FormulaCode
  | [] => .eq 0 0
  | i::l => .both (f i) (CodeAll f l)

theorem code_all (H : CountModel X) (f : I → FormulaCode) (l : List I) (v : List X) :
    CodeSat H (CodeAll f l) v ↔ ∀ i ∈ l, CodeSat H (f i) v := by
  induction l with
  | nil => simp [CodeAll,CodeSat]
  | cons i l ih => simp [CodeAll,CodeSat,ih]

def QuantifyBlock : ℕ → FormulaCode → FormulaCode
  | 0,p => p
  | n+1,p => .ex (QuantifyBlock n p)

theorem quantify_block (H : CountModel X) (n : ℕ) (p : FormulaCode) (v : List X) :
    CodeSat H (QuantifyBlock n p) v ↔ ∃ a : Fin n → X, CodeSat H p (List.ofFn a ++ v) := by
  induction n generalizing v with
  | zero =>
    simp only [QuantifyBlock,List.ofFn_zero,List.nil_append]
    exact ⟨fun h => ⟨Fin.elim0,h⟩,fun ⟨_,h⟩ => h⟩
  | succ n ih =>
    simp only [QuantifyBlock,CodeSat,ih]
    constructor
    · rintro ⟨x,a,h⟩
      exact ⟨Fin.snoc a x,by rw [List.ofFn_succ']; simpa using h⟩
    rintro ⟨a,h⟩
    exact ⟨a (Fin.last n),fun i => a i.castSucc,by
      rw [List.ofFn_succ'] at h; simpa [Function.comp_def] using h⟩

theorem lookup_front (x : X) (a : Fin n → X) (v : List X) (i : Fin n) :
    Lookup x (List.ofFn a ++ v) i.val = a i := by
  simp [Lookup,List.getElem?_append_left]

theorem lookup_back (x : X) (a : Fin n → X) (v : List X) (i : ℕ) :
    Lookup x (List.ofFn a ++ v) (n+i) = Lookup x v i := by
  simp [Lookup,List.getElem?_append_right]

theorem args_of_fn (x : X) (v : List X) (f : Fin n → ℕ) :
    ArgsAt x v (List.ofFn f) = List.ofFn (Lookup x v ∘ f) := by
  simp [ArgsAt,List.map_ofFn]

end SparseFO
