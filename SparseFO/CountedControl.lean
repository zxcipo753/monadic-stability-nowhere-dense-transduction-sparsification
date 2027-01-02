module
public import SparseFO.FiniteExecution

@[expose] public section
open Function Finset
namespace SparseFO
variable {X Y : Type}

def advanceClock (step : X → Y ⊕ X) (z : ℕ × X) : (ℕ × Y) ⊕ (ℕ × X) :=
  match step z.2 with
  | .inl y => .inl (z.1+1,y)
  | .inr t => .inr (z.1+1,t)

variable {step : X → Y ⊕ X} {x : X} {k : ℕ} {y : Y}

theorem advance_clock (h : ReachesOutput step x k y) (i : ℕ) :
    ReachesOutput (advanceClock step) (i,x) k (i+k,y) := by
  induction h generalizing i with
  | last e => exact .last (by simp only [advanceClock,e])
  | @next s u k y e _ ih =>
    rw [show i+(k+1)=i+1+k by omega]
    exact .next (u := (i+1,u)) (by simp only [advanceClock,e]) (ih (i+1))

theorem clock_stops (h : StopsAt step x) : StopsAt (advanceClock step) (0,x) := by
  obtain ⟨i,z,p⟩ := h
  exact ⟨i,_,advance_clock p 0⟩

def timeRun (step : X → Y ⊕ X) (x : X) (h : StopsAt step x) :=
  runUntil (advanceClock step) (0,x) (clock_stops h)

theorem time_run (h : StopsAt step x) (t : ReachesOutput step x k y) :
    timeRun step x h = (k,y) := by
  rw [timeRun,run_until _ (advance_clock t 0),Nat.zero_add]

end SparseFO
