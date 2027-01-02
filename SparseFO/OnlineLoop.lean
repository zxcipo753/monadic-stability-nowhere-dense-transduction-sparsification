module
public import SparseFO.TrialPrinter

@[expose] public section
open Function Finset
namespace SparseFO

abbrev TrialSource := ℕ → Prog × Prog
abbrev AnswerFile := ℕ × List Bool

def readPrinted (src : TrialSource) (j : ℕ) : FilePair :=
  let p := printFrame (src j)
  let z := readTrial (frameBytes p.1 ++ (frameBytes p.2 ++ []))
  (z.1,z.2.1)

theorem read_printed (src : TrialSource) (j : ℕ) :
    readPrinted src j = ((src j).1.bits,(src j).2.bits) := by
  simp only [readPrinted,print_frame,readTrial,peel_frame]

def advanceTrial (src : TrialSource) (m : ℕ) (d : BitFiles) (j : ℕ) : AnswerFile ⊕ ℕ :=
  let p := readPrinted src j
  if testHead (imageValue m d p.1) then .inl (j,imageValue m d p.2) else .inr (j+1)

def runSearch (src : TrialSource) (m : ℕ) (d : BitFiles)
    (h : StopsAt (advanceTrial src m d) 0) :=
  runUntil (advanceTrial src m d) 0 h

def acceptsTrial (src : TrialSource) (m : ℕ) (d : BitFiles) (j : ℕ) :=
  testHead (imageValue m d (readPrinted src j).1)

def initialAnswer (src : TrialSource) (m : ℕ) (d : BitFiles) (j : ℕ) : AnswerFile :=
  (j,imageValue m d (readPrinted src j).2)

theorem advance_trial (src : TrialSource) (m : ℕ) (d : BitFiles) (j : ℕ) :
    advanceTrial src m d j = if acceptsTrial src m d j then .inl (initialAnswer src m d j)
      else .inr (j+1) := rfl

theorem first_acceptance {src : TrialSource} {m : ℕ} {d : BitFiles} {i : ℕ}
    (ok : acceptsTrial src m d i = true)
    (first : ∀ j < i, acceptsTrial src m d j ≠ true) (j : ℕ) (lo : j ≤ i) :
    ReachesOutput (advanceTrial src m d) j (i-j+1) (initialAnswer src m d i) := by
  by_cases v : j = i
  · subst j
    rw [Nat.sub_self]
    exact .last (by rw [advance_trial,ite_eq_left ok])
  have w : j < i := by omega
  rw [show i-j+1 = (i-(j+1)+1)+1 by omega]
  exact .next (u := j+1) (by rw [advance_trial,ite_eq_right (first j w)])
    (first_acceptance ok first (j+1) w)
termination_by i-j

/-- Charges are evaluated along the same path as the controller. A missed
answer is printed, framed and skipped without executing its instructions. -/
def trialWork (setup : ℕ → ℕ) (src : TrialSource) (m : ℕ) (d : BitFiles) (j : ℕ) :=
  let p := readPrinted src j
  (setup j + (j+2) + frameDuration (src j)) + frameTicks p.1 p.2 +
    fileTime m d p.1 + if acceptsTrial src m d j then fileTime m d p.2 else 0

def executionWork {X Y : Type} (step : X → Y ⊕ X) (cost : X → ℕ) (x : X)
    (h : StopsAt step x) : ℕ :=
  cost x + match e : step x with
  | .inl _ => 0
  | .inr u => executionWork step cost u (stop_next h e)
termination_by remainingMoves h
decreasing_by exact less_moves _ e

def searchWork (setup : ℕ → ℕ) (src : TrialSource) (m : ℕ) (d : BitFiles)
    (h : StopsAt (advanceTrial src m d) 0) :=
  executionWork (advanceTrial src m d) (trialWork setup src m d) 0 h

end SparseFO
