module
public import SparseFO.RackMountPrice

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} [ShelfKeys L] {w : ℕ} {T U : Type}
    [Fintype U] [Encodable U] (a : Fits L w) (R : GraphReader L T)
    (S : GraphReader (StepSymbol L T) U) (b : ℕ → ℕ) (d : ℕ)

theorem run_price {n m : ℕ} {P : Type} (Q : ℕ → GraphQuestion P 0) (f : P ≃ Fin m)
    (work : ℕ → ℕ) {Z : Type} (A : ℕ → SchemeData L) (D : StructureOn L Z)
    {E : Fin n → Fin n → Prop} (h : BudgetGraph b E) (s : Simple E)
    (M : MarkInput n P) (i : ℕ) (first : FirstPass A D i)
    (sat : ∀ j, Sat (assignment E M) (Q j) Fin.elim0 ↔ PassesAt A D j) :
    FinishesGuard Q f work E M i
      ((↑(∑ j ∈ Icc 0 i, clockPrice b d Q work m j):ℝ)*((n:ℝ)+1)^(2+tolerance d)) := by
  intro g hg u q
  let C := clockPrice b d Q work m
  have t (j) := clock_price b d Q f work j h s hg M u
  have yes (j) : (q j).1 = true ↔ PassesAt A D j := (t j).2.1.trans (sat j)
  rw [Nat.cast_sum]
  refine ⟨fun j _ => (t j).1,guard_budget (C := fun j => C j) (q := q) ((yes i).mpr first.1)
    ?_ le_rfl (fun j _ => (t j).2.2)⟩
  exact fun j lt => Bool.eq_false_iff.mpr fun w => (not_lt_of_ge (first.2 j ((yes j).mp w))) lt

def guardPrice (i : ℕ) := ∑ j ∈ Icc 0 i, clockPrice b d (guardQuestion (numericLayout L) R S a)
  (guardFront R S a (numericLayout L)) (Fintype.card (U ⊕ Empty)) j

theorem guard_price (Z X Y W : Type) [Finite W]
    (D : StructureOn L Z) (e : Z ≃ Option X)
    (H : Facts T Unit Empty Y) (p : X → Y) (G : Facts U Unit Empty W) (y : Option Y → W)
    (old : CorrectGraph H R (prefixReduct (pushModel e D)) p)
    (new : CorrectGraph G S (numericStep (pushModel e D) H p) y)
    (mem : BudgetGraph b (G.binary ())) (s : Simple (G.binary ()))
    (i : ℕ) (first : FirstPass (UniversalSchedule a) D i) :
    NumericGuard R S a (testNumbers U) D e G p y i
      (guardPrice a R S b d i*((Nat.card W:ℝ)+1)^(2+tolerance d)) := by
  refine ⟨first,fun j _ => guard_front R S a _ j,?_⟩
  intro n v M
  have h : BudgetGraph b (indexedEdge v G) := budget_subgraph b mem v v.injective (fun _ _ x => x)
  have r : Simple (indexedEdge v G) := ⟨fun _ => s.1 _,fun _ _ => s.2 _ _⟩
  have eq : Nat.card W = n := (Nat.card_congr v.symm).trans (Nat.card_fin _)
  rw [eq]
  exact run_price b d _ _ _ _ D h r M i first
    (fun j => numeric_correct R S a j D e H p G y old new v)

def bankPrice (i : ℕ) :=
  let F := UniversalSchedule a i
  shelfQuote b d (rowFeed F R S (numericLayout L)) (Fintype.card (U ⊕ RowPalette F)) + 1

def corePrice (i : ℕ) := guardPrice a R S b d i + bankPrice a R S b d i + 1

end SparseFO
