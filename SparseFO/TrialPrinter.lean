module
public import SparseFO.WriterExecution
public import SparseFO.CountedControl

@[expose] public section
open Function Finset
namespace SparseFO

abbrev FilePair := List Bool × List Bool

inductive FrameState where
  | guard (q : Prog) (s : PrintState)
  | reply (g : List Bool) (s : PrintState)

def frameStep : FrameState → FilePair ⊕ FrameState
  | .guard q s =>
    match writerStep s with
    | .inl g => .inr (.reply g ([.visit q],[]))
    | .inr u => .inr (.guard q u)
  | .reply g s =>
    match writerStep s with
    | .inl y => .inl (g,y)
    | .inr u => .inr (.reply g u)

theorem reply_print {s : PrintState} {k : ℕ} {y : List Bool}
    (t : ReachesOutput writerStep s k y) (g : List Bool) :
    ReachesOutput frameStep (.reply g s) k (g,y) := by
  induction t with
  | last h => exact .last (by simp only [frameStep,h])
  | @next s u k y h _ ih => exact .next (u := .reply g u) (by simp only [frameStep,h]) ih

theorem guard_print {s : PrintState} {k : ℕ} {g : List Bool}
    (q : Prog) (t : ReachesOutput writerStep s k g) :
    ReachesOutput frameStep (.guard q s) (k+(printLength q+1)) (g,q.bits) := by
  induction t with
  | last h =>
    rw [Nat.add_comm]
    exact .next (u := .reply _ ([.visit q],[])) (by simp only [frameStep,h])
      (reply_print (writer_execution q) _)
  | @next s u k y h _ ih =>
    rw [Nat.succ_add]
    exact .next (u := .guard q u) (by simp only [frameStep,h]) ih

def frameStart (p : Prog × Prog) := FrameState.guard p.2 ([.visit p.1],[])

def printFrame (p : Prog × Prog) : FilePair :=
  runUntil frameStep (frameStart p) ⟨_,_,guard_print p.2 (writer_execution p.1)⟩

def frameDuration (p : Prog × Prog) :=
  (timeRun frameStep (frameStart p) ⟨_,_,guard_print p.2 (writer_execution p.1)⟩).1

theorem print_frame (p : Prog × Prog) : printFrame p = (p.1.bits,p.2.bits) :=
  run_until _ (guard_print p.2 (writer_execution p.1))

theorem frame_duration (p : Prog × Prog) :
    ReachesOutput frameStep (frameStart p) (frameDuration p) (printFrame p) := by
  have t : ReachesOutput frameStep (frameStart p) (printLength p.1+1+(printLength p.2+1))
      (p.1.bits,p.2.bits) := guard_print p.2 (writer_execution p.1)
  unfold frameDuration
  rw [time_run _ t,print_frame]
  exact t

end SparseFO
