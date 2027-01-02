module
public import SparseFO.Minors
public import Mathlib.Tactic.DeriveFintype

@[expose] public section
namespace SparseFO

/-- The universe is the disjoint union of all stored sorts. Sort predicates,
including the real sort, are part of U. -/
structure Facts (U B N X : Type) where
  unary : U → X → Prop
  binary : B → X → X → Prop
  bit : N → Prop

inductive Sentence (U B N : Type) : ℕ → Type where
  | eq {n} : Fin n → Fin n → Sentence U B N n
  | unary {n} : U → Fin n → Sentence U B N n
  | binary {n} : B → Fin n → Fin n → Sentence U B N n
  | bit {n} : N → Sentence U B N n
  | neg {n} : Sentence U B N n → Sentence U B N n
  | conj {n} : Sentence U B N n → Sentence U B N n → Sentence U B N n
  | ex {n} : Sentence U B N (n+1) → Sentence U B N n

variable {U B N X : Type} {n : ℕ}

def Sat (D : Facts U B N X) :
    {n : ℕ} → Sentence U B N n → (Fin n → X) → Prop
  | _,.eq i j,a => a i = a j
  | _,.unary u i,a => D.unary u (a i)
  | _,.binary b i j,a => D.binary b (a i) (a j)
  | _,.bit z,_ => D.bit z
  | _,.neg f,a => ¬ Sat D f a
  | _,.conj f g,a => Sat D f a ∧ Sat D g a
  | _,.ex f,a => ∃ x, Sat D f (Fin.cons x a)

inductive Vertex (B X : Type) where
  | base : X → Vertex B X
  | left : B → X → Vertex B X
  | right : B → X → Vertex B X
  | marker : Vertex B X
  deriving Fintype

inductive Tag (U B N : Type) where
  | base
  | left : B → Tag U B N
  | right : B → Tag U B N
  | data : U → Tag U B N
  | marker
  | truth : N → Tag U B N
  deriving Fintype

def Edge (D : Facts U B N X) : Vertex B X → Vertex B X → Prop
  | .base x,.left _ y | .base x,.right _ y => x = y
  | .left _ y,.base x | .right _ y,.base x => x = y
  | .left b x,.right d y | .right d y,.left b x => b = d ∧ D.binary b x y
  | _,_ => False

def Mark (D : Facts U B N X) : Tag U B N → Vertex B X → Prop
  | .base,.base _ => True
  | .left b,.left d _ | .right b,.right d _ => b = d
  | .data u,.base x => D.unary u x
  | .marker,.marker => True
  | .truth z,.marker => D.bit z
  | _,_ => False

def GraphHost (D : Facts U B N X) : Facts (Tag U B N) Unit Empty (Vertex B X) :=
  ⟨Mark D,fun _ => Edge D,Empty.elim⟩

theorem graph_simple (D : Facts U B N X) : Simple (Edge D) := by
  constructor
  · intro x
    cases x <;> exact id
  · intro x y
    cases x <;> cases y <;> exact id

theorem graph_domain (D : Facts U B N X) (u : U) (v : Vertex B X) :
    Mark D (.data u) v ↔ ∃ x, v = .base x ∧ D.unary u x := by
  cases v <;> simp [Mark]

/-- The two new bound variables name a left and a right port.
Original variables are shifted twice, including when i and j coincide. -/
def Walk (b : B) (i j : Fin n) : Sentence (Tag U B N) Unit Empty n :=
  .ex (.ex (.conj (.unary (.left b) 1) (.conj (.unary (.right b) 0)
    (.conj (.binary () i.succ.succ 1)
      (.conj (.binary () 1 0) (.binary () 0 j.succ.succ))))))

def Compile : {n : ℕ} → Sentence U B N n → Sentence (Tag U B N) Unit Empty n
  | _,.eq i j => .eq i j
  | _,.unary u i => .unary (.data u) i
  | _,.binary b i j => Walk b i j
  | _,.bit z => .ex (.conj (.unary .marker 0) (.unary (.truth z) 0))
  | _,.neg f => .neg (Compile f)
  | _,.conj f g => .conj (Compile f) (Compile g)
  | _,.ex f => .ex (.conj (.unary .base 0) (Compile f))

theorem walk_correct (D : Facts U B N X) (a : Fin n → X) (b : B) (i j : Fin n) :
    Sat (GraphHost D) (Walk b i j) (Vertex.base ∘ a) ↔ D.binary b (a i) (a j) := by
  have e : (1 : Fin (n+2)) = Fin.succ 0 := rfl
  simp only [Walk,Sat,e,Fin.cons_succ,Fin.cons_zero,Function.comp_apply,GraphHost]
  constructor
  · rintro ⟨l,r,hl,hr,hx,hb,hy⟩
    cases l <;> try contradiction
    cases r <;> try contradiction
    simp only [Mark,Edge] at hl hr hx hb hy
    subst_vars
    exact hb.2
  · exact fun h => ⟨.left b (a i),.right b (a j),rfl,rfl,rfl,⟨rfl,h⟩,rfl⟩

/-- The translation is uniform in the database, including X empty. -/
theorem compile_correct (D : Facts U B N X) (f : Sentence U B N n) (a : Fin n → X) :
    Sat (GraphHost D) (Compile f) (Vertex.base ∘ a) ↔ Sat D f a := by
  induction f with
  | eq i j => exact ⟨fun e => Vertex.base.inj e,fun e => congrArg Vertex.base e⟩
  | unary => exact Iff.rfl
  | binary b i j => exact walk_correct D a b i j
  | bit z =>
    simp only [Compile,Sat,GraphHost,Fin.cons_zero]
    constructor
    · rintro ⟨x,h,g⟩
      cases x <;> simp_all [Mark]
    · exact fun h => ⟨.marker,trivial,h⟩
  | neg _ ih => exact not_congr (ih a)
  | conj _ _ ih ig => exact and_congr (ih a) (ig a)
  | ex f ih =>
    have step (x : X) : Sat (GraphHost D) (Compile f) (Fin.cons (.base x) (Vertex.base ∘ a)) ↔
        Sat D f (Fin.cons x a) := by
      have e : Fin.cons (Vertex.base (B := B) x) (Vertex.base ∘ a) =
          Vertex.base ∘ Fin.cons x a := by
        funext i
        cases i using Fin.cases <;> simp
      rw [e]
      exact ih _
    simp only [Compile,Sat,Fin.cons_zero]
    constructor
    · rintro ⟨v,h,g⟩
      cases v with
      | base x => exact ⟨x,(step x).mp g⟩
      | _ => exact False.elim h
    · rintro ⟨x,h⟩
      exact ⟨.base x,trivial,(step x).mpr h⟩

end SparseFO
