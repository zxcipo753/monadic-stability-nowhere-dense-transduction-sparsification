module
public import SparseFO.GuardPass
public import SparseFO.HigherWindows

@[expose] public section
open Function Finset
namespace SparseFO


variable {P Z : Type} {n m : ℕ} (Q : ℕ → GraphQuestion P 0) (f : P ≃ Fin m) (work : ℕ → ℕ)

def FinishesGuard (E : Fin n → Fin n → Prop) (b : MarkInput n P) (i : ℕ) (B : ℝ) :=
  ∀ g, ShowsGraph g E → ∀ u : GuardOrder Q n g,
    let q := guardReply Q f work n g b u
    (∀ j ≤ i, GuardEvidence Q f n g b u j) ∧
    ∃ t, GuardRun q 0 t i ∧ ReachesOutput (guardNext q) 0 (i+1) i ∧ (t:ℝ) ≤ B

theorem raise_guard {E : Fin n → Fin n → Prop} {b : MarkInput n P} {i : ℕ} {B C : ℝ}
    (r : FinishesGuard Q f work E b i B) (h : B ≤ C) : FinishesGuard Q f work E b i C := by
  intro g e u
  obtain ⟨a,t,s,l,bd⟩ := r g e u
  exact ⟨a,t,s,l,bd.trans h⟩

theorem guard_inputs (E : Fin n → Fin n → Prop) :
    ∃ g, ShowsGraph g E ∧ Nonempty (GuardOrder Q n g) := by
  classical
  let g := storeMarks (Equiv.refl (Fin n)) (fun i j => decide (E i j))
  refine ⟨g,?_,⟨fun i => (binderFiles (observedCode n g (Q i)).1).out⟩⟩
  intro i j
  simp [g,storeMarks,readStore,rowRead]

variable {L : ℕ → Type} {T U W X Y : Type}
    [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    [Encodable (Σ n, L n)] [ReadableKey (Σ n, L n)]
    (R : GraphReader L T) (S : GraphReader (StepSymbol L T) U)
    {w : ℕ} (a : Fits L w)

def guardFront (z : SliceLayout L) (i : ℕ) :=
  (readSchedule a i).code.ticks + (currentGuard z R S a i).ticks

def FrontTrace (z : SliceLayout L) (i : ℕ) :=
  let x := (readSchedule a i).code
  let y := issueGuard z R S x.value
  RecordTrace x x.ticks x.value ∧ FeedTrace y y.ticks (guardQuestion z R S a i) ∧
  guardFront R S a z i = x.ticks + y.ticks

theorem guard_front (z : SliceLayout L) (i : ℕ) : FrontTrace R S a z i :=
  ⟨record_trace _,feed_trace _,rfl⟩

end SparseFO
