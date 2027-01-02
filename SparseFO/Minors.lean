module
public import SparseFO.Logic
public import Mathlib.Data.Fintype.Sum

@[expose] public section
namespace SparseFO

variable {X : Type}

/-- Reachability in at most r steps, with the entire walk inside S. -/
def Within (E : X → X → Prop) (S : X → Prop) (x : X) : ℕ → X → Prop
  | 0, y => S x ∧ x = y
  | r+1, y => Within E S x r y ∨ (S y ∧ ∃ z, Within E S x r z ∧ E z y)

def CliqueMinor (E : X → X → Prop) (r n : ℕ) : Prop :=
  ∃ (S : Fin n → X → Prop) (c : Fin n → X),
    (∀ i, S i (c i)) ∧ (∀ i j x, S i x → S j x → i = j) ∧
    (∀ i x, S i x → Within E (S i) (c i) r x) ∧
    ∀ i j, i ≠ j → ∃ x y, S i x ∧ S j y ∧ E x y

def Simple (E : X → X → Prop) := (∀ x, ¬ E x x) ∧ (∀ x y, E x y → E y x)

def Triples : Family 3 :=
  fun _ R => ∀ t, R t ↔ t 0 ≠ t 1 ∧ t 0 ≠ t 2 ∧ t 1 ≠ t 2

theorem triples_stable : MonadicallyStable Triples := by
  apply symmetry_stable (C := Unit)
  intro X _ R h
  refine ⟨fun _ => (),fun e _ t => ?_⟩
  rw [h,h]
  simp only [Function.comp_apply, e.injective.ne_iff]

abbrev IncVertex (R : Rel 3 X) := X ⊕ {t // R t}

def Incidence (R : Rel 3 X) : IncVertex R → IncVertex R → Prop
  | .inl x,.inr t => ∃ i, t.val i = x
  | .inr t,.inl x => ∃ i, t.val i = x
  | _,_ => False

theorem incidence_simple (R : Rel 3 X) : Simple (Incidence R) := by
  constructor
  · rintro (x|t) <;> exact id
  · rintro (x|t) (y|s) <;> exact id

theorem incidence_minor (n : ℕ) (R : Rel 3 (Fin (n+1))) (h : Triples _ R) :
    CliqueMinor (Incidence R) 1 n := by
  let S : Fin n → IncVertex R → Prop := fun i x =>
    Sum.elim (fun y => y = i.succ) (fun t => t.val 0 = i.succ) x
  refine ⟨S,fun i => .inl i.succ,fun _ => rfl,?_,?_,?_⟩
  · rintro i j (x|t) hi hj
    · exact Fin.succ_injective _ (Eq.trans (Eq.symm hi) hj)
    · exact Fin.succ_injective _ (Eq.trans (Eq.symm hi) hj)
  · rintro i (x|t) hx
    · exact Or.inl ⟨rfl,congrArg Sum.inl (Eq.symm hx)⟩
    · exact Or.inr ⟨hx,_,⟨rfl,rfl⟩,0,hx⟩
  · intro i j ne
    let a : Fin 3 → Fin (n+1) := fun v => if v = 0 then i.succ else if v = 1 then j.succ else 0
    have ha : R a := (h a).mpr (by simp [a,ne])
    exact ⟨.inr ⟨a,ha⟩,.inl j.succ,rfl,rfl,1,rfl⟩

/-- Proposition S10.2, for every positive input size including sizes one and two. -/
theorem tuple_incidence : MonadicallyStable Triples ∧
    ∀ n : ℕ, ∃ R : Rel 3 (Fin (n+1)), Triples _ R ∧
      Simple (Incidence R) ∧ CliqueMinor (Incidence R) 1 n := by
  refine ⟨triples_stable,fun n => ?_⟩
  let R : Rel 3 (Fin (n+1)) := fun t => t 0 ≠ t 1 ∧ t 0 ≠ t 2 ∧ t 1 ≠ t 2
  exact ⟨R,fun _ => Iff.rfl,incidence_simple R,incidence_minor n R (fun _ => Iff.rfl)⟩

/-- A leaf has one parent, and a parent is never a leaf. -/
def StarForest (E : X → X → Prop) : Prop :=
  ∃ f : X → Option X, (∀ x y, f x = some y → f y = none) ∧
    ∀ x y, E x y ↔ f x = some y ∨ f y = some x

theorem forest_simple {E : X → X → Prop} (h : StarForest E) : Simple E := by
  obtain ⟨f,hf,e⟩ := h
  constructor
  · intro x hx
    have a := or_self_iff.mp ((e x x).mp hx)
    have bad := a.symm.trans (hf x x a)
    cases bad
  · exact fun x y a => (e y x).mpr ((e x y).mp a).symm

abbrev Grid (n : ℕ) := Fin n ⊕ (Fin n ⊕ (Fin n × Fin n))

def RowParent {n : ℕ} : Grid n → Option (Grid n)
  | .inr (.inr (i,_)) => some (.inl i)
  | _ => none

def ColParent {n : ℕ} : Grid n → Option (Grid n)
  | .inr (.inr (_,j)) => some (.inr (.inl j))
  | _ => none

def Links (f : X → Option X) (x y : X) := f x = some y ∨ f y = some x

/-- Proposition S10.3. Both forests use precisely the same finite vertex set. -/
theorem two_forests (n : ℕ) :
    ∃ E F : Grid n → Grid n → Prop, StarForest E ∧ StarForest F ∧
      CliqueMinor (fun x y => E x y ∨ F x y) 2 n := by
  let S : Fin n → Grid n → Prop := fun i x =>
    Sum.elim (fun a => a = i) (Sum.elim (fun a => a = i) (fun a => a.1 = i)) x
  refine ⟨Links RowParent,Links ColParent,⟨RowParent,?_,fun _ _ => Iff.rfl⟩,
    ⟨ColParent,?_,fun _ _ => Iff.rfl⟩,S,Sum.inl,fun _ => rfl,?_,?_,?_⟩
  · rintro (x|y|⟨i,j⟩) z h <;> simp [RowParent] at h
    subst z
    rfl
  · rintro (x|y|⟨i,j⟩) z h <;> simp [ColParent] at h
    subst z
    rfl
  · rintro i j (x|y|a) hi hj <;> exact Eq.trans (Eq.symm hi) hj
  · rintro i (x|y|⟨a,b⟩) hx
    · exact Or.inl (Or.inl ⟨rfl,congrArg Sum.inl (Eq.symm hx)⟩)
    · change y = i at hx
      subst y
      exact Or.inr ⟨rfl,.inr (.inr (i,i)),Or.inr ⟨rfl,_,⟨rfl,rfl⟩,
        Or.inl (Or.inr rfl)⟩,Or.inr (Or.inl rfl)⟩
    · change a = i at hx
      subst a
      exact Or.inl (Or.inr ⟨rfl,_,⟨rfl,rfl⟩,Or.inl (Or.inr rfl)⟩)
  · exact fun i j _ => ⟨.inr (.inr (i,j)),.inr (.inl j),rfl,rfl,Or.inr (Or.inl rfl)⟩

end SparseFO
