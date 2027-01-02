module
public import SparseFO.TrialEvents

@[expose] public section
open Function Finset
namespace SparseFO


universe u
abbrev Filled {I : Type} (B : I → Type u) (l : List I) := ∀ i, i ∈ l → B i

def noEntries {I : Type} {B : I → Type u} : Filled B [] := fun _ h => False.elim (by simp at h)

def addEntry {I : Type} [DecidableEq I] {B : I → Type u} {i : I} {l : List I}
    (v : B i) (t : Filled B l) : Filled B (i::l) := fun j h =>
  if w : j = i then w.symm ▸ v else t j ((List.mem_cons.mp h).resolve_left w)

def receiveEntries {I : Type} [Fintype I] (e : EnumPlan) {B : I → Type u}
    (t : Filled B (e.visit I)) : ∀ j, B j := fun j => t j (e.covers I j)

theorem add_entry {I : Type} [DecidableEq I] {B : I → Type u} (v : ∀ i, B i) (i : I) (l : List I) :
    addEntry (B := B) (l := l) (v i) (fun j _ => v j) = fun j _ => v j := by
  funext j h
  by_cases w : j = i
  · subst j; simp [addEntry]
  simp [addEntry,w]

/-- A continuation is a typed return address. The two list frames
store the remaining keys of a dependent table. The numeral frame
copies one successor at a time. -/
inductive TrialStack where
  | parse {A : Type 1} (p : RecordFeed A) (k : A → TrialStack)
  | field {A : Type} (p : Feed A) (k : A → TrialStack)
  | build (p : Forge) (k : Prog → TrialStack)
  | digits (n acc : ℕ) (k : ℕ → TrialStack)
  | columns {I : Type} [Fintype I] {B : I → Type} (v : ∀ i, Feed (B i))
      (l : List I) (k : Filled B l → TrialStack)
  | records {I : Type} [Fintype I] {B : I → Type 1} (v : ∀ i, RecordFeed (B i))
      (l : List I) (k : Filled B l → TrialStack)
  | openCase (p : MillCase)
  | publish (x y : Prog)
  | retired

def openColumns (e : EnumPlan) {I : Type} [Fintype I] {B : I → Type} (v : ∀ i, Feed (B i)) :
    (l : List I) → (Filled B l → TrialStack) → TrialStack
  | [],k => k noEntries
  | i::l,k =>
    let _ := e.equal I
    .field (v i) fun x => .columns v l fun t => k (addEntry x t)

def openRecords (e : EnumPlan) {I : Type} [Fintype I] {B : I → Type 1} (v : ∀ i, RecordFeed (B i)) :
    (l : List I) → (Filled B l → TrialStack) → TrialStack
  | [],k => k noEntries
  | i::l,k =>
    let _ := e.equal I
    .parse (v i) fun x => .records v l fun t => k (addEntry x t)

end SparseFO
