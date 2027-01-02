module
public import SparseFO.GraphController
public import SparseFO.BinaryDescent

@[expose] public section
open Function Finset
namespace SparseFO
variable {n i j k : ℕ} {c : WindowCode n} {p : BitStore} {y : List ℕ}

abbrev PendingTests := List (Descent × ℕ)

inductive IntervalState (n : ℕ) where
  | visit (todo : PendingTests) (hits : List ℕ)
  | paint (d : Descent) (l : ℕ) (todo : PendingTests) (hits : List ℕ)
      (left : CopyProgram) (rows : BitStore) (row : Array Bool)
  | read (d : Descent) (l : ℕ) (todo : PendingTests) (hits : List ℕ) (state : AnswerState n)

def endPoint (l : ℕ) : Descent → ℕ
  | .single => l+1
  | .split a _ => l+2*a

def continueTests (d : Descent) (l : ℕ) (t : PendingTests) (s : List ℕ) (v : Bool) :
    IntervalState n :=
  if v then match d with
    | .single => .visit t (l::s)
    | .split a q => .visit ((q,l+a)::(q,l)::t) s
  else .visit t s

def intervalStep (c : WindowCode n) (p : BitStore) : IntervalState n → List ℕ ⊕ IntervalState n
  | .visit [] h => .inl h
  | .visit ((d,l)::t) s => .inr (.paint d l t s c.paint #[] #[])
  | .paint d l t s [] a _ => .inr (.read d l t s (beginAnswer c.check a))
  | .paint d l t s ([]::w) a b => .inr (.paint d l t s w (a.push b) #[])
  | .paint d l t s ((q::r)::w) a b =>
    .inr (.paint d l t s (r::w) a (b.push (q.eval p l (endPoint l d))))
  | .read d l t s x =>
    match answerStep x with
    | .inl row => .inr (continueTests d l t s (rowRead row 0))
    | .inr z => .inr (.read d l t s z)

def IntervalRun (c : WindowCode n) (p : BitStore) (x : IntervalState n) (b : ℕ) (y : List ℕ) :=
  ∃ j ≤ b, ReachesOutput (intervalStep c p) x j y

theorem interval_next {x z : IntervalState n}
    (e : intervalStep c p x = .inr z) (h : IntervalRun c p z k y) (b : k+1 ≤ j) :
    IntervalRun c p x j y := by
  obtain ⟨i,r,w⟩ := h
  exact ⟨i+1,by omega,.next e w⟩

theorem interval_read (d : Descent) (l : ℕ) (t : PendingTests) (s : List ℕ)
    {x : AnswerState n} {row : Array Bool} (r : ReachesOutput answerStep x i row)
    (h : IntervalRun c p (continueTests d l t s (rowRead row 0)) k y) :
    IntervalRun c p (.read d l t s x) (i+k) y := by
  induction r with
  | last e => exact interval_next (by rw [intervalStep,e]) h (by omega)
  | next e _ ih => exact interval_next (by rw [intervalStep,e]) (ih h) (by omega)

end SparseFO
