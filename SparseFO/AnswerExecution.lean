module
public import SparseFO.AnswerOpcode
public import SparseFO.CountedControl

@[expose] public section
open Function Finset
namespace SparseFO
variable {n m : ℕ}

theorem answer_dispatch (t : ReadyTape n) (s : TapeState) :
    AnswersIn (.dispatch,t,s) (4*tapeQuery t+1) ((t.foldl oneTick s).stack.headD #[]) := by
  induction t generalizing s with
  | nil => exact ⟨1,le_rfl,.last rfl⟩
  | cons op t ih =>
    rw [List.foldl_cons]
    have e : tapeQuery (op::t) = opcodeTicks (fun _ => 0) (fun _ => 0) op + tapeQuery t := rfl
    rw [e,mul_add,add_assoc]
    exact answer_opcode op t s (ih _)

def beginAnswer (t : ReadyTape n) (a : BitStore) : AnswerState n :=
  (.dispatch,t,⟨a,[],[]⟩)

theorem answer_stops (t : ReadyTape n) (a : BitStore) : StopsAt answerStep (beginAnswer t a) := by
  obtain ⟨j,_,p⟩ := answer_dispatch t ⟨a,[],[]⟩
  exact ⟨j,_,p⟩

def measuredAnswer (t : ReadyTape n) (a : BitStore) :=
  timeRun answerStep (beginAnswer t a) (answer_stops t a)

theorem answer_execution (t : ReadyTape n) (a : BitStore) :
    let v := measuredAnswer t a
    ReachesOutput answerStep (beginAnswer t a) v.1 v.2 ∧
    v.2 = executeTape t a ∧ v.1 ≤ 4*tapeQuery t+1 := by
  obtain ⟨j,u,p⟩ := answer_dispatch t ⟨a,[],[]⟩
  dsimp only [measuredAnswer]
  rw [time_run (answer_stops t a) p]
  exact ⟨p,rfl,u⟩

theorem answer_width (t : ObjectTape n) (a : BitStore) (m : ℕ) :
    ((measuredAnswer (t.map relocate) a).1+(m+1)*(n+1))*tapeWidth m t ≤ consultTape m t := by
  have h := (answer_execution (t.map relocate) a).2.2
  apply Nat.mul_le_mul_right
  omega

end SparseFO
