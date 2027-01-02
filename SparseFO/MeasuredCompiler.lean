module
public import SparseFO.MachineSearch

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    [Fintype (L 0)] [Encodable (L 0)] [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    (c : SymbolIndex L) {w m : ℕ} (a : Fits L w)
variable {M : IndexMachine} (e : Generates M (requestTrial c a)) (r : ℕ) (h : LadderBook L)

/-- Recompute the local polynomial by running the index machine with its
transition clock on the prefix found by the refutation search. -/
def measuredFiles (z : CompilerFiles) :=
  let y := parsePlans z.1
  let k := y.1.1
  let v := sequentialPlan (movesBy e) (generatedBy e) (dataBudget L w) (k+2) 0
  (boundWord k y.1.2 (y.2.1,v),z.2)

def compileMeasured (b : ℕ → ℕ) (t : ℕ) :=
  (compileTrials c a r b t).map (measuredFiles c a e)

def installedMeasured :=
  measuredFiles c a e (getTrials c a r (QueryReplies h) (trial_termination c a r h))

theorem measured_replay :
    ∃ t, ∀ b, (∀ i < StageLimit t, b i = QueryReplies h i) →
      (∀ j < t, compileMeasured c a e r b j = none) ∧
      compileMeasured c a e r b t = some (installedMeasured c a e r h) := by
  refine ⟨Nat.find (image_termination c a r h),?_⟩
  intro b g
  obtain ⟨early,last⟩ := (issued_trials c a r h).2 b g
  exact ⟨fun j u => by rw [compileMeasured,early j u]; rfl,
    by rw [compileMeasured,last,Option.map_some,installedMeasured,get_trials]⟩

theorem measured_compiler :
    let z := installedMeasured c a e r h
    let S := UniversalSchedule a
    let y := parsePlans z.1
    let k := y.1.1
    let b := y.1.2
    (∀ X D, Gamma h X D → PassesAt S D k) ∧ CommonDecoder S k (Gamma h) ∧
    (∀ X D, Gamma h X D → ∀ i ≤ k, PassesAt S D i →
      ¬ CliqueMinor ((BuiltHost (S i).desc D).binary ()) r b) ∧
    (∀ m (D : InputFamily L m), fileTime m (dataFiles D) z.2.1 ≤ y.2.1.atSize m) ∧
    (∀ D : InputFamily L 0, let bits := false :: (dictionary (L 0)).map (emptyFlags D)
      imageValue 0 (dataFiles D) z.2.1 = bits ∧ machineSearch c a e D = (0,bits) ∧
      machineTime c a e D ≤ y.2.2.atSize 0) ∧
    ∀ m (D : InputFamily L m), Gamma h _ (inputFamily D) → ∀ x : Fin m, x.val = 0 →
      let i := codeIndex c a x (sendInput D)
      let u := machineSearch c a e D
      i ≤ k ∧ FirstPass S (inputFamily D) i ∧
      PortReport (S k) c x D k (imageValue m (dataFiles D) z.2.1).reverse ∧
      Published c a x D h r k k ∧ Published c a x D h r k i ∧
      u.1 = i+1 ∧ PortReport (S i) c x D i u.2.reverse ∧ machineTime c a e D ≤ y.2.2.atSize m := by
  have h₀ := trial_compiler c a r h
  dsimp only [installedMeasured,measuredFiles]
  rw [parse_plans,generated_by]
  obtain ⟨pass,common,excl,fixed,empty,nonempty⟩ := h₀
  refine ⟨pass,common,excl,fun m D => (fixed m D).1,?_,?_⟩
  · intro D
    rw [(machine_search c a e D).1,(machine_search c a e D).2]
    exact ⟨(empty D).1,online_empty c a (movesBy e) D _⟩
  intro m D mem x eq
  obtain ⟨l,t,v,p,q,_⟩ := nonempty m D mem x eq
  rw [(machine_search c a e D).1,(machine_search c a e D).2]
  exact ⟨l,t,v,p,q,online_nonempty c a (movesBy e) D x eq l⟩

end SparseFO
