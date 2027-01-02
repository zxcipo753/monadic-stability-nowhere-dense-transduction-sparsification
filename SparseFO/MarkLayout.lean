module
public import SparseFO.MarkProgram

@[expose] public section
open Function Finset
namespace SparseFO
variable {n Q : ℕ} {P : Type}

/-- The live set is the domain allocated for a unary result. Sentence
results can be read at any index, even when the live set is empty. -/
inductive FitsRows : {P : Type} → MarkProgram n Q P → Finset (Fin n) → Bool → Prop where
  | read {P : Type} (j : P) (S) : FitsRows (.read j) S true
  | combine {P : Type} {I : Type} [Fintype I] {f : I → MarkProgram n Q P} {S u}
      (tab : (I → Bool) → Bool) (good : ∀ i, FitsRows (f i) S u) :
      FitsRows (.combine f tab) S u
  | any {P : Type} {p : MarkProgram n Q P} {S} (u) (good : FitsRows p S true) : FitsRows (.any S p) S u
  | around {P : Type} {p : MarkProgram n Q P} {S} (r) (good : FitsRows p S true) :
      FitsRows (.around S r p) S true
  | split {P : Type} {I J : Type} [Fintype I] [Fintype J] {k : ℕ} {D : I → BlockData n k}
      {route : Fin n → I} {which : Fin n → Option (Fin k)}
      {src : J → MarkProgram n Q P}
      {sub : I → Option (Fin k) → ReplyBits J k Q → MarkProgram n Q (Frozen J k Q)}
      {S : Finset (Fin n)} (base : ∀ j, FitsRows (src j) S true)
      (inside : ∀ i, (D i).child ⊆ S) (removed : ∀ i z, (D i).gone z ∈ S)
      (routed : ∀ x ∈ S, (which x).isNone = true → x ∈ (D (route x)).child)
      (next : ∀ i z r, FitsRows (sub i z r) (D i).child z.isNone) :
      FitsRows (.split D route which src sub) S true

theorem broadcasts {p : MarkProgram n Q P} {S u} (h : FitsRows p S u)
    (a : MarkInput n P) (x y : Fin n) (b : u = false) :
    runMarks p a x = runMarks p a y := by
  induction h with
  | read | around | split => contradiction
  | any => rw [runMarks]
  | combine tab _ ih =>
    rw [runMarks]
    exact congrArg tab (funext fun i => ih i a b)

end SparseFO
