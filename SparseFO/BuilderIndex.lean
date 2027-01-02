module
public import SparseFO.BuilderTerms

@[expose] public section
open Function Finset
namespace SparseFO
variable {M : IndexMachine} {pc i k : ℕ} {y : Prog × Prog}

/-- Register zero selects the requested block. Register one is private
to term construction and is returned to zero by every numeral. -/
def trialBlocks (src : TrialSource) : ℕ → ℕ → ℕ → List BuildOp
  | 0,j,_ => pairBlock (src j)
  | k+1,j,pc =>
    let w := pairBlock (src j)
    let next := pc+2+w.length
    .take 0 (pc+2) :: .go next :: (w ++ trialBlocks src k (j+1) next)

theorem trial_blocks (src : TrialSource) (k j i : ℕ)
    (h : SectionAt M pc (trialBlocks src k j pc)) :
    ∃ t, ReachesOutput (buildStep M) (atBuild pc i 0 []) t (src (j+min i k)) := by
  induction k generalizing j i pc with
  | zero =>
    rw [Nat.min_zero,add_zero]
    exact ⟨_,write_pair (src j) i h⟩
  | succ k ih =>
    rw [trialBlocks] at h
    have w := section_tail (section_tail h)
    cases i with
    | zero =>
      rw [Nat.zero_min,add_zero]
      exact ⟨_,.next (by simp [buildStep,atBuild,section_head h])
        (write_pair (src j) 0 (section_left w))⟩
    | succ i =>
      have a := section_right w
      obtain ⟨r,e⟩ := ih (j+1) i a
      rw [show j+min (i+1) (k+1) = j+1+min i k by omega]
      refine ⟨r+1+1,.next (u := atBuild (pc+1) i 0 []) ?_ (.next ?_ e)⟩
      · simp [buildStep,atBuild,section_head h]
      simp only [buildStep,atBuild,section_head (section_tail h)]

def boundedMachine (src : TrialSource) (k : ℕ) : IndexMachine :=
  ⟨(trialBlocks src k 0 0).toArray,1⟩

def boundedTrials (src : TrialSource) (k : ℕ) : TrialSource :=
  fun i => src (min i k)

theorem bounded_machine (src : TrialSource) (k : ℕ) :
    Generates (boundedMachine src k) (boundedTrials src k) := by
  intro i
  have h : SectionAt (boundedMachine src k) 0 (trialBlocks src k 0 0) := by
    intro j op u
    simpa [boundedMachine] using u
  have r := trial_blocks src k 0 i h
  rw [zero_add] at r
  exact r

end SparseFO
