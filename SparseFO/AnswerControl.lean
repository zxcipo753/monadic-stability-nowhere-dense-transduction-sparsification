module
public import SparseFO.GraphEvaluation

@[expose] public section
open Function Finset
namespace SparseFO
variable {n k : ℕ}

/-- The only growing row is private until it is pushed. Each transition
reads at most one port, one register slot, or one address in a ROM. -/
inductive AnswerControl (n : ℕ) where
  | dispatch
  | fill (acc : Array Bool) (cells : List (CellMux ℕ ℕ))
  | select (i : ℕ) (keys : List (Fin n × WirePort ℕ ℕ)) (rom : List (Array Bool))
  | copy (acc : Array Bool) (i : ℕ) (rom : List (Array Bool))
  | pop (regs : BitStore) (left : ℕ)

abbrev AnswerState (n : ℕ) := AnswerControl n × ReadyTape n × TapeState

def answerStep : AnswerState n → Array Bool ⊕ AnswerState n
  | (.dispatch,[],s) => .inl (s.stack.headD #[])
  | (.dispatch,.put b l::t,s) => .inr (.fill #[] (b::l),t,s)
  | (.dispatch,.fetch keys b l::t,s) => .inr (.select n keys (b::l),t,s)
  | (.dispatch,.enter m::t,s) => .inr (.pop #[] m,t,s)
  | (.dispatch,.leave::t,s) => .inr (.dispatch,t,⟨s.saved.headD #[],s.stack,s.saved.tail⟩)
  | (.dispatch,.choose z::t,s) =>
    let a := s.stack.headD #[]
    let b := s.stack.tail.headD #[]
    let row := cond (portRead (readStore s.regs) z) b a
    .inr (.dispatch,t,{s with stack := row :: s.stack.tail.tail})
  | (.fill a [],t,s) | (.copy a _ [],t,s) =>
    .inr (.dispatch,t,{s with stack := a::s.stack})
  | (.fill a (.wire v :: l),t,s) =>
    .inr (.fill (a.push (portRead (readStore s.regs) v)) l,t,s)
  | (.fill a (.mux v p q :: l),t,s) =>
    .inr (.fill a (cond (portRead (readStore s.regs) v) p q :: l),t,s)
  | (.select i [] rom,t,s) => .inr (.copy #[] i rom,t,s)
  | (.select i ((x,v)::l) rom,t,s) =>
    .inr (.select (cond (portRead (readStore s.regs) v) (min x.val i) i) l rom,t,s)
  | (.copy a i (b::l),t,s) => .inr (.copy (a.push (rowRead b i)) i l,t,s)
  | (.pop a 0,t,s) => .inr (.dispatch,t,⟨a,s.stack,s.regs::s.saved⟩)
  | (.pop a (_+1),t,⟨u,[],v⟩) => .inr (.dispatch,t,⟨a,[],u::v⟩)
  | (.pop a (m+1),t,⟨u,b::l,v⟩) => .inr (.pop (a.push b) m,t,⟨u,l,v⟩)

def AnswersIn (s : AnswerState n) (k : ℕ) (y : Array Bool) :=
  ∃ j ≤ k, ReachesOutput answerStep s j y

variable {x s : AnswerState n} {y : Array Bool} {j : ℕ}

theorem answer_next (e : answerStep x = .inr s) (a : AnswersIn s k y) (b : k+1 ≤ j) :
    AnswersIn x j y := by
  obtain ⟨i,h,u⟩ := a
  exact ⟨i+1,by omega,.next e u⟩

theorem answer_extend {α : Type} (a : Array α) (v : α) (l : List α) :
    a.push v ++ l.toArray = a ++ (v::l).toArray := by
  apply Array.toList_inj.mp
  simp

end SparseFO
