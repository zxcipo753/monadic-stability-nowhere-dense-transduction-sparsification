module
public import SparseFO.BuilderIndex

@[expose] public section
open Function Finset
namespace SparseFO
variable {M : IndexMachine} {pc i k : ℕ} {y : Prog × Prog}

variable (src : TrialSource)

def compiledSource (k : ℕ) := generatedBy (bounded_machine src k)
def compileSteps (k : ℕ) := movesBy (bounded_machine src k)

theorem compiled_source (k : ℕ) {i : ℕ} (h : i ≤ k) :
    compiledSource src k i = src i := by
  rw [compiledSource,generated_by,boundedTrials,min_eq_left h]

theorem compiled_steps (k : ℕ) {i : ℕ} (h : i ≤ k) :
    ReachesOutput (buildStep (boundedMachine src k)) (startBuild (boundedMachine src k) i)
      (compileSteps src k i) (src i) := by
  rw [← compiled_source src k h]
  exact measured_build (bounded_machine src k) i

def compiledPlan (k : ℕ) (s : LoopBound) :=
  sequentialPlan (compileSteps src k) (compiledSource src k) s (k+1) 0

variable {m : ℕ} {d : BitFiles} {s : LoopBound}

theorem prefix_builder (u : inputCells d ≤ s.atSize m) (l : i ≤ k)
    (ok : acceptsTrial src m d i = true) (first : ∀ j < i, acceptsTrial src m d j ≠ true)
    (h : StopsAt (advanceTrial src m d) 0) :
    let f := compiledSource src k
    ∃ p : StopsAt (advanceTrial f m d) 0,
      runSearch f m d p = runSearch src m d h ∧
      searchWork (compileSteps src k) f m d p ≤ (compiledPlan src k s).atSize m := by
  intro f
  have r (j : ℕ) (b : j ≤ i) : readPrinted f j = readPrinted src j := by
    rw [read_printed,read_printed]
    dsimp only [f]
    rw [compiled_source src k (b.trans l)]
  have a : acceptsTrial f m d i = true := by
    rw [acceptsTrial,r i le_rfl]
    exact ok
  have b : ∀ j < i, acceptsTrial f m d j ≠ true := by
    intro j e
    rw [acceptsTrial,r j e.le]
    exact first j e
  have p : StopsAt (advanceTrial f m d) 0 := ⟨_,_,first_acceptance a b 0 (Nat.zero_le _)⟩
  obtain ⟨eq,t⟩ := search_price (compileSteps src k) f u a b (k+1) (by omega) p
  refine ⟨p,?_,t⟩
  rw [eq,runSearch,run_until h (first_acceptance ok first 0 (Nat.zero_le _)),
    initialAnswer,r i le_rfl]
  rfl

end SparseFO
