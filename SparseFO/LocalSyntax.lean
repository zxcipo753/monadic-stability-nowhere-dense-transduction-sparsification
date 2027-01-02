module
public import SparseFO.Fans
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma

@[expose] public section
open Finset Function
open scoped Classical
namespace SparseFO

/-- The live predicate lets an empty graph be evaluated using an ambient carrier
with a dummy value for unused variable slots. Quantifiers only range over live points. -/
structure Canvas (P : Type) where
  X : Type
  E : X → X → Prop
  simple : Simple E
  live : X → Prop
  color : P → X → Prop

def Span : ℕ → ℕ
  | 0 => 1
  | q+1 => 8 * Span q

def Radius : ℕ → ℕ
  | 0 => 1
  | q+1 => Radius q + 8 * Span q

variable {P : Type} {q j : ℕ}

theorem span_pos (q : ℕ) : 0 < Span q := by
  induction q with
  | zero => exact Nat.one_pos
  | succ _ ih => rw [Span]; omega

theorem span_radius (q : ℕ) : Span q ≤ Radius q := by
  cases q <;> simp [Span,Radius]

theorem span_mono (h : q ≤ j) : Span q ≤ Span j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [Span]; omega

theorem radius_mono (h : q ≤ j) : Radius q ≤ Radius j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [Radius]; omega

abbrev Ink (P : Type) := ∀ G : Canvas P, G.X → Prop
abbrev GTest (P : Type) := ∀ G : Canvas P, (G.X → Prop) → (ℕ → G.X) → Prop
abbrev Answer (P : Type) := ∀ G : Canvas P, (ℕ → G.X) → Prop

def Full (F : GTest P) : Answer P := fun G => F G G.live
def OnInk (M : Ink P) (i : ℕ) : GTest P := fun G _ a => M G (a i)
def CloseTo (P : Type) (i j d : ℕ) : GTest P := fun G S a => Within G.E S (a i) d (a j)
def Quantify (z : ℕ) (F : GTest P) : GTest P :=
  fun G S a => ∃ x, S x ∧ F G S (update a z x)
def InGround (G : Canvas P) (a : ℕ → G.X) (U : Finset ℕ) := ∀ i ∈ U, G.live (a i)
def CoversBalls (G : Canvas P) (a : ℕ → G.X) (U : Finset ℕ) (r : ℕ) (S : G.X → Prop) :=
  ∀ i ∈ U, ∀ x, Within G.E G.live (a i) r x → S x

/-- Each constructor is a formation rule. The two indices are the remaining
quantifier budget and an upper bound on the set of free variables. -/
inductive Budget (useMark : Ink P → Prop) : ℕ → Finset ℕ → GTest P → Prop where
  | eq {q i j} : Budget useMark q {i,j} (fun _ _ a => a i = a j)
  | adj {q i j} : Budget useMark q {i,j} (fun G _ a => G.E (a i) (a j))
  | dist {q i j d} : d ≤ Span q → Budget useMark q {i,j} (CloseTo P i j d)
  | mark {q i M} : useMark M → Budget useMark q {i} (OnInk M i)
  | neg {q U F} : Budget useMark q U F → Budget useMark q U (fun G S a => ¬ F G S a)
  | all {q U} {I : Type} [Finite I] {F : I → GTest P} :
      (∀ i, Budget useMark q U (F i)) → Budget useMark q U (fun G S a => ∀ i, F i G S a)
  | ex {q U z F} : z ∉ U → Budget useMark q (insert z U) F → Budget useMark (q+1) U (Quantify z F)
  | enlarge {q U V F} : U ⊆ V → Budget useMark q U F → Budget useMark q V F

variable {M N : Ink P → Prop} {F : GTest P} {U V : Finset ℕ}

theorem budget_raise (b : Budget M q U F) (sub : ∀ A, M A → N A) (le : q ≤ j) :
    Budget N j U F := by
  induction b generalizing j with
  | eq => exact .eq
  | adj => exact .adj
  | dist h => exact .dist (h.trans (span_mono le))
  | mark h => exact .mark (sub _ h)
  | neg _ ih => exact .neg (ih le)
  | all _ ih => exact .all (fun i => ih i le)
  | ex fresh _ ih =>
    cases j with
    | zero => omega
    | succ j => exact .ex fresh (ih (by omega))
  | enlarge inc _ ih => exact .enlarge inc (ih le)

theorem budget_agree (b : Budget M q U F) (G : Canvas P) (S : G.X → Prop)
    {a c : ℕ → G.X} (eq : ∀ i ∈ U, a i = c i) : F G S a ↔ F G S c := by
  induction b generalizing a c with
  | @eq _ i j => dsimp only; rw [eq i (by simp),eq j (by simp)]
  | @adj _ i j => dsimp only; rw [eq i (by simp),eq j (by simp)]
  | @dist _ i j _ _ => unfold CloseTo; rw [eq i (by simp),eq j (by simp)]
  | @mark _ i _ _ => unfold OnInk; rw [eq i (by simp)]
  | neg _ ih => exact not_congr (ih eq)
  | all _ ih => exact forall_congr' fun i => ih i eq
  | @ex _ _ z _ _ _ ih =>
    refine exists_congr fun x => and_congr_right fun _ => ih ?_
    intro i hi
    by_cases e : i = z
    · simp [e]
    rw [update_of_ne e,update_of_ne e,eq i ((mem_insert.mp hi).resolve_left e)]
  | enlarge inc _ ih => exact ih fun i hi => eq _ (inc hi)

structure LocalAt (q : ℕ) (U : Finset ℕ) (F : GTest P) : Prop where
  tight : ∀ G a, InGround G a U → Full F G a → ∀ i ∈ U, ∀ j ∈ U,
    Within G.E G.live (a i) (Span q) (a j)
  fixed : ∀ G a, InGround G a U → ∀ S, (∀ x, S x → G.live x) →
    CoversBalls G a U (Radius q) S → (F G S a ↔ Full F G a)

theorem local_raise (h : LocalAt q U F) (le : q ≤ j) : LocalAt j U F := by
  refine ⟨fun G a m g i hi l hl => within_longer (h.tight G a m g i hi l hl) (span_mono le),
    fun G a m S sub balls => h.fixed G a m S sub ?_⟩
  exact fun i hi x path => balls _ hi x (within_longer path (radius_mono le))

def InputInk (P : Type) (A : Ink P) := ∃ p, A = fun G => G.color p

/-- Elementary operations on sets, including a single greedy selection.
Every constructor is uniform across graphs, with fixed finite branching. -/
inductive SetsFrom (base : Ink P → Prop) : Ink P → Prop where
  | given {M : Ink P} : base M → SetsFrom base M
  | inter {M N : Ink P} : SetsFrom base M → SetsFrom base N → SetsFrom base (fun G x => M G x ∧ N G x)
  | diff {M N : Ink P} : SetsFrom base M → SetsFrom base N → SetsFrom base (fun G x => M G x ∧ ¬ N G x)
  | balls {M : Ink P} (d : ℕ) : SetsFrom base M → SetsFrom base
      (fun G x => ∃ y, G.live y ∧ M G y ∧ Within G.E G.live y d x)
  | pick {M A : Ink P} : SetsFrom base M → (∀ G, (∃ y, G.live y ∧ M G y) →
      ∃ v, G.live v ∧ M G v ∧ ∀ y, A G y ↔ y = v) →
      (∀ G y, A G y → G.live y ∧ M G y) → SetsFrom base A

def UnarySet (_i : ℕ) (F : GTest P) : Ink P :=
  fun G x => G.live x ∧ Full F G (fun _ => x)

def Available (P : Type) : ℕ → Ink P → Prop
  | 0 => InputInk P
  | q+1 => SetsFrom (fun A => Available P q A ∨ ∃ (i : ℕ) (F : GTest P),
      Budget (Available P q) q {i} F ∧ LocalAt q {i} F ∧ A = UnarySet i F)

theorem available_next {A : Ink P} (h : Available P q A) : Available P (q+1) A := by
  rw [Available]
  exact .given (Or.inl h)

theorem available_input {A : Ink P} (h : InputInk P A) : Available P q A := by
  induction q with
  | zero => exact h
  | succ _ ih => exact available_next ih

end SparseFO
