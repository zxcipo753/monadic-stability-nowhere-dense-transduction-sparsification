module
public import SparseFO.WordBounds
public import SparseFO.WordLoader

@[expose] public section
open Function Finset
namespace SparseFO
variable {m : ℕ} {d : BitFiles}

/-- Charge the loader, an input sweep, and sequential instruction
access. One return traversal of the control tape per local tick also
covers transfers into and out of branch bodies. -/
def fileTime (m : ℕ) (d : BitFiles) (l : List Bool) :=
  (inputCells d + m + 1) + (2*(l.length+1))*(imageSteps m d l+1)

def fileLimit (s : LoopBound) (l : List Bool) :=
  (s.plus linearSlot).plus ((LoopBound.fixed (2*(l.length+1))).times
    (((LoopBound.fixed (loaderSteps l 0)).plus ((readImage l).bound s (.fixed 1))).plus (.fixed 1)))

theorem file_time {s : LoopBound} (h : inputCells d ≤ s.atSize m) (l : List Bool) :
    fileTime m d l ≤ (fileLimit s l).atSize m := by
  rw [fileTime,add_assoc (inputCells d)]
  exact loops_plus (loops_plus h (linear_slot _)) (loops_times (loops_fixed _ _)
    (loops_plus (loops_plus (loops_fixed _ _) (closed_bound h _)) (loops_fixed 1 _)))

theorem file_output (l : List Bool) :
    (imageValue m d l).length ≤ fileTime m d l := by
  have t := word_length m d [] (readImage l)
  have h := Nat.le_mul_of_pos_left (imageSteps m d l+1) (by omega : 0 < 2*(l.length+1))
  unfold imageValue fileTime
  unfold imageSteps at h ⊢
  omega

end SparseFO
