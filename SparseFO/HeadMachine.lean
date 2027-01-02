module
public import SparseFO.GeneratedFiles

@[expose] public section
open Function Finset
namespace SparseFO
/-- The bit directly under the read head is at the front of the right
list. Moving past the data exposes a zero. All four stores are stacks. -/
structure HeadState where
  back : List Bool
  front : List Bool
  work : List Bool
  written : List Bool

def observed (s : HeadState) : BitState := ⟨s.back.length,s.work,s.written⟩

def recorded (s : HeadState) := tapeContents (s.back.reverse ++ s.front)

def stepHead (s : HeadState) : Pulse → HeadState
  | .right => {s with back := s.front.headD false :: s.back, front := s.front.tail}
  | .left => match s.back with
    | [] => s
    | b::l => {s with back := l,front := b::s.front}
  | .copy => {s with work := s.front.headD false :: s.work}
  | .one => {s with work := true :: s.work}
  | .flip => {s with work := (!(s.work.headD false)) :: s.work.tail}
  | .meet => {s with work :=
      (s.work.tail.headD false && s.work.headD false) :: s.work.tail.tail}
  | .emit => {s with work := s.work.tail,written := s.work.headD false :: s.written}

theorem record_extend (s : List Bool) : tapeContents (s ++ [false]) = tapeContents s := by
  funext i
  unfold tapeContents
  by_cases h : i < s.length
  · rw [List.getElem?_append_left h]
  rw [List.getElem?_eq_none (not_lt.mp h),List.getElem?_append_right (not_lt.mp h)]
  cases i-s.length <;> rfl

theorem record_preserved (s : HeadState) (p : Pulse) :
    recorded (stepHead s p) = recorded s := by
  rcases s with ⟨l,r,w,o⟩
  cases p with
  | left => cases l <;> simp [recorded,stepHead]
  | right =>
    cases r with
    | nil => simpa [recorded,stepHead] using record_extend l.reverse
    | cons => simp [recorded,stepHead]
  | _ => rfl

theorem record_here (s : HeadState) :
    recorded s (observed s).head = s.front.headD false := by
  rw [observed,recorded,tapeContents,List.getElem?_append_right (by simp)]
  simp only [List.length_reverse,Nat.sub_self]
  cases s.front <;> rfl

theorem head_step (s : HeadState) (p : Pulse) :
    observed (stepHead s p) = pulseStep (recorded s) (observed s) p := by
  cases p with
  | left =>
    rcases s with ⟨l,r,w,o⟩
    cases l <;> rfl
  | copy => rw [pulseStep,record_here]; rfl
  | _ => rfl

/-- Three fetches and at most eight stack operations, counting both
reads for a conjunction as well as the result write and head motion. -/
def headLoop (s : HeadState) : List Bool → HeadState × ℕ
  | a::b::c::l =>
    let z := headLoop (stepHead s (decodePulse (unpackOp a b c))) l
    (z.1,z.2+11)
  | _ => (s,0)

theorem head_loop (s : HeadState) (p : List Pulse) :
    observed (headLoop s (pulseFile p)).1 = pulseRun (recorded s) (observed s) p ∧
    (headLoop s (pulseFile p)).2 = 11*p.length := by
  induction p generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons j p ih =>
    let r := packOp (pulseForm j)
    have e : decodePulse (unpackOp r.1 r.2.1 r.2.2) = j := by cases j <;> rfl
    have f : pulseFile (j::p) = r.1::r.2.1::r.2.2::pulseFile p := rfl
    rw [f,headLoop,e]
    simp only [(ih (stepHead s j)).1,(ih (stepHead s j)).2,record_preserved,head_step,
      List.length_cons,Nat.mul_succ]
    exact ⟨rfl,trivial⟩

end SparseFO
