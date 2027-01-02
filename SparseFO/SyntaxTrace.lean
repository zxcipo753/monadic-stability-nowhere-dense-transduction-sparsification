module
public import SparseFO.GraphInterpreter

@[expose] public section
open Function Finset
namespace SparseFO


/-- Formation of a typed object. Proof fields only certify a completed
record. All operationally used fields are read from the argument. -/
inductive Formation : {A : Type 1} → {v : A} → FormJob v → ℕ → A → Prop where
  | record {A} (x : A) : Formation (.record x) 1 x
  | call {A B} {a : A} {p : FormJob a} {f : A → B} {k : ∀ i, FormJob (f i)} {u v x y} :
      Formation p u x → Formation (k x) v y → Formation (.call f p k) (1+u+v) y
  | table {I : Type} [Fintype I] {D : I → Type 1} {v : ∀ i, D i}
      {p : ∀ i, FormJob (v i)} {t : I → ℕ} {x : ∀ i, D i} :
      (∀ i, Formation (p i) (t i) (x i)) → Formation (.table p) (1+∑ i, (1+t i)) x
  | pack {A B} {a : A} {p : FormJob a} {attach : ∀ y, y = a → B} {x u} (e : x = a) :
      Formation p u x → Formation (.pack p attach) (1+u) (attach x e)

theorem formation {A} {v : A} (p : FormJob v) : Formation p p.steps p.exec.val := by
  induction p with
  | record x => exact .record x
  | call f a k h g =>
    rw [FormJob.steps,FormJob.exec]
    exact .call h (g a.exec.val)
  | table t h =>
    rw [FormJob.steps,FormJob.exec]
    exact .table (t := fun i => (t i).steps) (x := fun i => (t i).exec.val) h
  | pack a f h =>
    rw [FormJob.steps,FormJob.exec]
    exact .pack a.exec.property h

theorem formation_exact {A} {v : A} {p : FormJob v} {x t} (h : Formation p t x) :
    t = p.steps ∧ x = v := by
  induction h with
  | record => exact ⟨rfl,rfl⟩
  | call _ _ a b =>
    rw [FormJob.steps,form_value,a.1,b.1,b.2,a.2]
    exact ⟨rfl,rfl⟩
  | table _ a =>
    rw [FormJob.steps]
    exact ⟨congrArg (1+·) (sum_congr rfl fun i _ => congrArg (1+·) (a i).1),
      funext fun i => (a i).2⟩
  | pack e _ a =>
    subst e
    rw [FormJob.steps,a.1]
    exact ⟨rfl,rfl⟩

end SparseFO
