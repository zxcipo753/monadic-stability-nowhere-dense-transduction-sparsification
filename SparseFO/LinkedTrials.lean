module
public import SparseFO.PrefixBuilder
public import SparseFO.MeasuredCompiler

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    [Fintype (L 0)] [Encodable (L 0)] [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    (c : SymbolIndex L) {w m : ℕ} (a : Fits L w)

/-- These are finite files and an instruction array. Register zero is
the requested trial number, with zero reserved for the empty case. -/
structure LinkedTrials where
  files : CompilerFiles
  machine : IndexMachine
  plan : LoopBound

def linkTrials (z : CompilerFiles) : LinkedTrials :=
  let k := (parsePlans z.1).1.1
  let src := requestTrial c a
  ⟨z,boundedMachine src (k+1),compiledPlan src (k+1) (dataBudget L w)⟩

def linkStage (r : ℕ) (b : ℕ → ℕ) (t : ℕ) :=
  (compileTrials c a r b t).map (linkTrials c a)

variable (r : ℕ) (h : LadderBook L)

def linkedTrials := linkTrials c a (getTrials c a r (QueryReplies h) (trial_termination c a r h))

theorem linked_stage :
    ∃ t, ∀ b, (∀ i < StageLimit t, b i = QueryReplies h i) →
      (∀ j < t, linkStage c a r b j = none) ∧
      linkStage c a r b t = some (linkedTrials c a r h) := by
  refine ⟨Nat.find (image_termination c a r h),?_⟩
  intro b g
  obtain ⟨early,last⟩ := (issued_trials c a r h).2 b g
  exact ⟨fun j u => by rw [linkStage,early j u]; rfl,
    by rw [linkStage,last,Option.map_some,linkedTrials,get_trials]⟩

def RunsLinked (z : LinkedTrials) (D : InputFamily L m) (out : AnswerFile) :=
  ∃ src : TrialSource, ∃ e : Generates z.machine src,
    ∃ p : StopsAt (advanceTrial (generatedBy e) m (dataFiles D)) 0,
    runSearch (generatedBy e) m (dataFiles D) p = out ∧
      searchWork (movesBy e) (generatedBy e) m (dataFiles D) p ≤ z.plan.atSize m

theorem runs_linked (z : CompilerFiles) (D : InputFamily L m) (i : ℕ)
    (l : i ≤ (parsePlans z.1).1.1+1)
    (ok : acceptsTrial (requestTrial c a) m (dataFiles D) i = true)
    (first : ∀ j < i, acceptsTrial (requestTrial c a) m (dataFiles D) j ≠ true) :
    RunsLinked (linkTrials c a z) D (onlineSearch c a D) := by
  exact ⟨_,bounded_machine (requestTrial c a) ((parsePlans z.1).1.1+1),
    prefix_builder _ (data_space a D) l ok first (request_stops c a D)⟩

end SparseFO
