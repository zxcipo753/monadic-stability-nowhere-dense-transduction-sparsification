module
public import SparseFO.BitNormalize

@[expose] public section
namespace SparseFO

def pulseForm : Pulse → FormOp
  | .right => .tick
  | .left => .push
  | .copy => .equal
  | .one => .relation
  | .flip => .invert
  | .meet => .meet
  | .emit => .existsOne

def decodePulse : FormOp → Pulse
  | .tick => .right
  | .push => .left
  | .equal => .copy
  | .relation => .one
  | .invert => .flip
  | .meet => .meet
  | .existsOne => .emit
  | .rename => .emit

def pulseFile (p : List Pulse) := packForms (p.map pulseForm)

def fetchPulses (t : ℕ → Bool) (s : BitState) : List Bool → BitState
  | a::b::c::l => fetchPulses t (pulseStep t s (decodePulse (unpackOp a b c))) l
  | _ => s

theorem pulse_file (t : ℕ → Bool) (p : List Pulse) (s : BitState) :
    fetchPulses t s (pulseFile p) = pulseRun t s p ∧ (pulseFile p).length = 3*p.length := by
  induction p generalizing s with
  | nil => simp [pulseFile,fetchPulses,pulseRun,packForms]
  | cons j p ih =>
    let r := packOp (pulseForm j)
    have e : decodePulse (unpackOp r.1 r.2.1 r.2.2) = j := by cases j <;> rfl
    have f : pulseFile (j::p) = r.1::r.2.1::r.2.2::pulseFile p := rfl
    rw [f,fetchPulses,e,(ih _).1]
    simp only [List.length_cons,(ih s).2,Nat.mul_succ]
    exact ⟨rfl,trivial⟩

/-- The instruction file is itself written by a pulse program.
The output stack is unwound once before the fetch loop. -/
def controlFile (p : List Pulse) :=
  (pulseRun (fun _ => false) blankBits (printBits bitLiteral (pulseFile p))).out.reverse

def controlSteps (p : List Pulse) :=
  (printBits bitLiteral (pulseFile p)).length + 2*(controlFile p).length + p.length

theorem control_file (p : List Pulse) : controlFile p = pulseFile p := by
  have t : RunBits (fun _ => false) ∘ bitLiteral = id :=
    funext fun i => (bit_literal _ i).1
  simp only [controlFile,blankBits,print_bits,t,List.map_id,List.append_nil,List.reverse_reverse]

theorem control_steps (p : List Pulse) : controlSteps p ≤ 16*p.length := by
  have h := print_length bitLiteral (pulseFile p) (fun y => (bit_literal (fun _ => false) y).2)
  rw [controlSteps,control_file]
  have g := (pulse_file (fun _ => false) p blankBits).2
  omega

def executeBits (s : List Bool) (p : List Pulse) :=
  fetchPulses (tapeContents s) blankBits (controlFile p)

theorem execute_bits (s : List Bool) (p : List Pulse) :
    executeBits s p = pulseRun (tapeContents s) blankBits p := by
  rw [executeBits,control_file,(pulse_file _ _ _).1]

end SparseFO
