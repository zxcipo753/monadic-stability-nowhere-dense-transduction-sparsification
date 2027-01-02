module
public import SparseFO.EntryNumbers

@[expose] public section
open Function Filter Finset
open Encodable
namespace SparseFO
section

variable {U B : Type} [Encodable U] [Encodable B]

def TextOf (U B : Type) [Encodable U] [Encodable B] :
    (n : ℕ) → FormulaCode → Sentence U B Empty (n+1)
  | _,.eq i j => .eq (FromNumber _ i 0) (FromNumber _ j 0)
  | n,.rel u _ => match (decode u : Option (U × Fin (n+1))) with
    | some (a,i) => .unary a i
    | none => .eq 0 0
  | n,.bind b _ _ => match (decode b : Option (B × Fin (n+1) × Fin (n+1))) with
    | some (a,i,j) => .binary a i j
    | none => .eq 0 0
  | n,.neg p => .neg (TextOf U B n p)
  | n,.both p q => .conj (TextOf U B n p) (TextOf U B n q)
  | n,.ex p => .ex (TextOf U B (n+1) p)

def WriteText : {n : ℕ} → Sentence U B Empty n → FormulaCode
  | _,.eq i j => .eq (encode i) (encode j)
  | _,.unary u i => .rel (encode (u,i)) []
  | _,.binary b i j => .bind (encode (b,i,j)) [] (.eq 0 0)
  | _,.bit z => z.elim
  | _,.neg p => .neg (WriteText p)
  | _,.conj p q => .both (WriteText p) (WriteText q)
  | _,.ex p => .ex (WriteText p)

theorem text_of {n : ℕ} (p : Sentence U B Empty n) :
    ∀ m (_ : n = m+1), HEq (TextOf U B m (WriteText p)) p := by
  induction p with
  | eq | unary | binary =>
    rintro m rfl
    simp [TextOf,WriteText,from_number,encodek]
  | bit z => exact z.elim
  | neg p h =>
    rintro m rfl
    rw [WriteText,TextOf,eq_of_heq (h _ rfl)]
  | conj p q h g =>
    rintro m rfl
    rw [WriteText,TextOf,eq_of_heq (h _ rfl),eq_of_heq (g _ rfl)]
  | ex p h =>
    rintro m rfl
    rw [WriteText,TextOf,eq_of_heq (h _ rfl)]

end
end SparseFO
