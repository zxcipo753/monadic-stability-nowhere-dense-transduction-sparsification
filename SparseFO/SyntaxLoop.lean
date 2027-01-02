module
public import SparseFO.DepthCompiler

@[expose] public section
open Function Finset
namespace SparseFO


/-- Typed straight-line and finite-loop code. The index is a specification
of the returned object. In a call the argument is computed before choosing
the continuation. A table materializes every cell of a dependent product. -/
inductive FormJob : {A : Type 1} → A → Type 2 where
  | record {A : Type 1} (v : A) : FormJob v
  | call {A B : Type 1} {v : A} (f : A → B) (arg : FormJob v)
      (body : ∀ y, FormJob (f y)) : FormJob (f v)
  | table {I : Type} [Fintype I] {B : I → Type 1} {v : ∀ i, B i}
      (entry : ∀ i, FormJob (v i)) : FormJob v
  | pack {A B : Type 1} {v : A} (arg : FormJob v)
      (attachProof : ∀ y, y = v → B) : FormJob (attachProof v rfl)

variable {A B D : Type 1}

def pairProof {a : A} (x : {y // y = a}) (f : ∀ z, z = a → B) : {y // y = f a rfl} :=
  ⟨f x.val x.property,by rcases x with ⟨_,rfl⟩; rfl⟩

def FormJob.exec : {A : Type 1} → {v : A} → FormJob v → {y : A // y = v}
  | _,_,.record a => ⟨a,rfl⟩
  | _,_,.call f a k =>
    let loop := fun y => (k y).exec
    let x := a.exec
    let y := loop x.val
    ⟨y.val,y.property.trans (congrArg f x.property)⟩
  | _,_,@FormJob.table _ _ _ _ t =>
    let z := fun i => (t i).exec
    ⟨fun i => (z i).val,funext fun i => (z i).property⟩
  | _,_,.pack a f =>
    pairProof a.exec f

def FormJob.steps : {A : Type 1} → {v : A} → FormJob v → ℕ
  | _,_,.record _ => 1
  | _,_,.call _ a k => 1+a.steps+(k a.exec.val).steps
  | _,_,@FormJob.table _ _ _ _ t => 1+∑ i, (1+(t i).steps)
  | _,_,.pack a _ => 1+a.steps

def FormJob.map {a : A} (p : FormJob a) (f : A → B) : FormJob (f a) :=
  .call f p (fun x => .record (f x))

def FormJob.pair {a : A} {b : B} (p : FormJob a) (q : FormJob b) (f : A → B → D) :
    FormJob (f a b) := .call (fun x => f x b) p fun x => q.map (f x)

theorem form_value {a : A} (p : FormJob a) : p.exec.val = a := p.exec.property

theorem form_steps {a : A} (p : FormJob a) : 1 ≤ p.steps := by
  cases p <;> rw [FormJob.steps] <;> omega

/-- Record one row for each valuation, using the same enumeration
for constructing a table and for looking up its entries. -/
def formTruth {I : Type} [Fintype I] [DecidableEq I] (v : (I → Bool) → Bool) :
    FormJob (fun b => ULift.up.{1,0} (v b)) :=
  .table fun _ => .record _

def FormJob.truth {I : Type} [Fintype I] [DecidableEq I] (v : (I → Bool) → Bool)
    (f : ((I → Bool) → Bool) → A) : FormJob (f v) :=
  (formTruth v).map (fun u => f (fun b => (u b).down))

end SparseFO
