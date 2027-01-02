module
public import SparseFO.TestScript

@[expose] public section
open Function Finset
namespace SparseFO
structure ColorSource {P : Type} (M : Ink P) : Type 1 where
  name : P
  valid : M = fun G => G.color name

inductive ColumnStep {P : Type} (q : ℕ) (C : Ink P → Type 1) : Ink P → Type 1 where
  | carry {M} : C M → ColumnStep q C M
  | test (i : ℕ) {F} : TestScript C q {i} F → LocalAt q {i} F →
      ColumnStep q C (UnarySet i F)
  | inter {M N} : ColumnStep q C M → ColumnStep q C N →
      ColumnStep q C (fun G x => M G x ∧ N G x)
  | diff {M N} : ColumnStep q C M → ColumnStep q C N →
      ColumnStep q C (fun G x => M G x ∧ ¬ N G x)
  | around {M} (d : ℕ) : ColumnStep q C M → ColumnStep q C (ScanAround M d)

def ColumnScript (P : Type) : ℕ → Ink P → Type 1
  | 0 => ColorSource
  | q+1 => ColumnStep q (ColumnScript P q)

variable {P : Type} {q : ℕ} {M : Ink P}

theorem script_ink (b : ColumnScript P q M) : ScanInk P q M := by
  induction q generalizing M with
  | zero => exact ⟨b.name,b.valid⟩
  | succ q ih =>
    rw [ScanInk]
    rw [ColumnScript] at b
    induction b with
    | carry m => exact .given (.inl (ih m))
    | test i t g => exact .given (.inr ⟨i,_,script_budget t (fun _ => ih),g,rfl⟩)
    | inter _ _ u v => exact .inter u v
    | diff _ _ u v => exact .diff u v
    | around d _ u => exact .around d u

def liftColumn (b : ColumnScript P q M) : ColumnScript P (q+1) M :=
  ColumnStep.carry b

def initialColumn (b : ColorSource M) : (q : ℕ) → ColumnScript P q M
  | 0 => b
  | q+1 => liftColumn (initialColumn b q)

inductive LeafProof (P : Type) (q : ℕ) : Finset ℕ → GTest P → Type 1 where
  | test {U F} : U.Nonempty → TestScript (ColumnScript P q) q U F →
      LocalAt q U F → LeafProof P q U F
  | bit {M : Ink P} : ColumnScript P q M → LeafProof P q ∅ (SetBit M)

structure TypedLeaf (P : Type) (q : ℕ) (U : Finset ℕ) where
  vars : Finset ℕ
  sub : vars ⊆ U
  body : GTest P
  witness : LeafProof P q vars body

variable {U : Finset ℕ}

def forgetLeaf (t : TypedLeaf P q U) : ScanLocalLeaf P q U :=
  ⟨t.vars,t.sub,t.body,by
    cases t with
    | mk v s f e =>
      cases e with
      | test n b g => exact Or.inl ⟨n,script_budget b (fun _ => script_ink),g⟩
      | bit b => exact Or.inr ⟨rfl,_,script_ink b,rfl⟩⟩

structure LocalScript (q : ℕ) (U : Finset ℕ) (A : Answer P) where
  index : Type
  [finite : Fintype index]
  [comparison : DecidableEq index]
  leaves : index → TypedLeaf P q U
  table : (index → Bool) → Bool
  law : ∀ G a, InGround G a U → ∀ v, (∀ i, v i = true ↔ Full (leaves i).body G a) →
    (table v = true ↔ A G a)

end SparseFO
