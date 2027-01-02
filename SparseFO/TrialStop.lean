module
public import SparseFO.TrialTape

@[expose] public section
open Function Finset
namespace SparseFO

variable {m : ℕ} {d : BitFiles}

def TrialTape.frames : TrialTape → ℕ
  | .stop => 0
  | .test _ _ p => p.frames+1

def TrialTape.hit (m : ℕ) (d : BitFiles) : TrialTape → Bool
  | .stop => false
  | .test g _ p => testHead (imageValue m d g) || p.hit m d

theorem read_extension (g a l : List Bool) :
    readTrial (frameBytes g ++ (frameBytes a ++ l)) = (g,a,l) := by
  simp only [readTrial,peel_frame]

theorem inspect_exact (p : TrialTape) :
    inspectTrials m d p.frames p.bytes = p.eval m d ∧
      inspectTicks m d p.frames p.bytes = p.steps m d := by
  induction p with
  | stop => exact ⟨rfl,rfl⟩
  | test g a p ih =>
    simp only [TrialTape.frames,inspectTrials,inspectTicks,read_trial,TrialTape.eval,TrialTape.steps,
      ih.1,ih.2,and_self]

theorem inspect_stops {p : TrialTape} (h : p.hit m d = true) (l : List Bool)
    (t : ℕ) (u : p.frames ≤ t) :
    inspectTrials m d t (p.bytes ++ l) = p.eval m d ∧
    inspectTicks m d t (p.bytes ++ l) = p.steps m d := by
  induction p generalizing t with
  | stop => cases h
  | test g a p ih =>
    rw [TrialTape.frames] at u
    cases t with
    | zero => omega
    | succ t =>
      simp only [TrialTape.bytes,List.append_assoc,inspectTrials,inspectTicks,read_extension,
        TrialTape.eval,TrialTape.steps]
      by_cases w : testHead (imageValue m d g) = true
      · simp [w]
      rw [TrialTape.hit,Bool.or_eq_true] at h
      obtain ⟨v,c⟩ := ih (h.resolve_left w) t (by omega)
      simp only [w,v,c,and_self]

theorem trials_output (p : TrialTape) : (p.eval m d).length ≤ p.steps m d := by
  induction p with
  | stop => exact Nat.zero_le _
  | test g a t ih =>
    rw [TrialTape.eval,TrialTape.steps]
    split
    · exact (file_output _).trans (Nat.le_add_left _ _)
    exact ih.trans (Nat.le_add_left _ _)

end SparseFO
