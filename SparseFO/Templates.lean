module
public import SparseFO.Promotion
public import Mathlib.Data.Fintype.Powerset

public section
open Finset
open scoped Classical
namespace SparseFO

/-- Boolean formulas over instances of R. A leaf names a list of variable
substitutions. The pair (i,a) selects entry a of the list in role i. -/
inductive Template (I : Type) (k : ℕ) where
  | atom : List (I × Fin k) → Template I k
  | top
  | neg : Template I k → Template I k
  | both : Template I k → Template I k → Template I k

variable {I : Type} [DecidableEq I] {k : ℕ} {X : I → Type}

def Assign (p : Lists X k) (x : (i : I) → X i) : List (I × Fin k) → (i : I) → X i
  | [] => x
  | (i,a)::s => Function.update (Assign p x s) i (p i a)

def Interpret (R : Matrix X) (p : Lists X k) (x : (i : I) → X i) : Template I k → Prop
  | .atom s => R (Assign p x s)
  | .top => True
  | .neg f => ¬ Interpret R p x f
  | .both f g => Interpret R p x f ∧ Interpret R p x g

def Meet {J : Type} (s : List J) (f : J → Template I k) : Template I k :=
  s.foldr (fun j g => .both (f j) g) .top

theorem meet_sat {J : Type} (R : Matrix X) (p : Lists X k) (x : (i : I) → X i)
    (s : List J) (f : J → Template I k) :
    Interpret R p x (Meet s f) ↔ ∀ j ∈ s, Interpret R p x (f j) := by
  induction s with
  | nil => simp [Meet,Interpret]
  | cons j s ih =>
    rw [show Meet (j::s) f = .both (f j) (Meet s f) from rfl,Interpret,ih]
    simp

noncomputable def MajorityFormula (f : Fin k → Template I k) : Template I k :=
  .neg (Meet (univ.filter (fun s : Finset (Fin k) => k < 2*s.card)).toList
    (fun s => .neg (Meet s.toList f)))

theorem majority_sat (R : Matrix X) (p : Lists X k) (x : (i : I) → X i)
    (f : Fin k → Template I k) :
    Interpret R p x (MajorityFormula f) ↔ Vote (fun a => Interpret R p x (f a)) := by
  let s := univ.filter (fun a => Interpret R p x (f a))
  simp only [MajorityFormula,Interpret,meet_sat,mem_toList,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    by_contra bad
    apply h
    intro u hu all
    have sub : u ⊆ s := fun i hi => mem_filter.mpr ⟨mem_univ _,all i hi⟩
    exact bad (lt_of_lt_of_le hu (Nat.mul_le_mul_left 2 (card_le_card sub)))
  · intro h neg
    exact neg s h (fun i hi => (mem_filter.mp hi).2)

noncomputable def Build (s : List I) (a : List (I × Fin k)) : Template I k :=
  match s with
  | [] => .atom a
  | i::t => MajorityFormula fun j => Build t ((i,j)::a)

theorem build_sat (s : List I) (a : List (I × Fin k)) (R : Matrix X)
    (p : Lists X k) (x : (i : I) → X i) :
    Interpret R p x (Build s a) ↔ Eval R p s (Assign p x a) := by
  induction s generalizing a with
  | nil => exact Iff.rfl
  | cons i t ih =>
    rw [Build,majority_sat,Eval]
    have eq : (fun j => Interpret R p x (Build t ((i,j)::a))) =
        Line (Eval R p t) i (p i) (Assign p x a) :=
      funext fun j => propext (ih ((i,j)::a))
    rw [eq]
    exact Iff.rfl

theorem promotion_formula (s : List I) (k : ℕ) :
    ∃ f : Template I k, ∀ (X : I → Type) (R : Matrix X) (p : Lists X k) x,
      Interpret R p x f ↔ Eval R p s x :=
  ⟨Build s [],fun _ R p x => build_sat s [] R p x⟩

theorem evaluation_unique (R : Matrix X) (p : Lists X k) (F : List I → Matrix X)
    (empty : F [] = R) (step : ∀ i t, (i::t).Nodup → F (i::t) = Promote (F t) i (p i))
    (s : List I) (nd : s.Nodup) : F s = Eval R p s := by
  induction s with
  | nil => exact empty
  | cons i s ih => rw [step i s nd,ih (List.nodup_cons.mp nd).2,Eval]

end SparseFO
