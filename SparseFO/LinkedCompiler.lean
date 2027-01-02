module
public import SparseFO.LinkedTrials

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    [Fintype (L 0)] [Encodable (L 0)] [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    (c : SymbolIndex L) {w m : ℕ} (a : Fits L w)

variable (r : ℕ) (h : LadderBook L)

/-- The finite program emitted from the ladder replies covers the
entire accepted range and agrees with the unrestricted search on the
promised inputs. No premise about a trial generator is needed. -/
theorem linked_compiler :
    let z := linkedTrials c a r h
    let S := UniversalSchedule a
    let y := parsePlans z.files.1
    let k := y.1.1
    let b := y.1.2
    (∀ X D, Gamma h X D → PassesAt S D k) ∧ CommonDecoder S k (Gamma h) ∧
    (∀ X D, Gamma h X D → ∀ i ≤ k, PassesAt S D i →
      ¬ CliqueMinor ((BuiltHost (S i).desc D).binary ()) r b) ∧
    (∀ j ≤ k+1, ReachesOutput (buildStep z.machine) (startBuild z.machine j)
      (compileSteps (requestTrial c a) (k+1) j) (requestTrial c a j)) ∧
    (∀ m (D : InputFamily L m), fileTime m (dataFiles D) z.files.2.1 ≤ y.2.1.atSize m) ∧
    (∀ D : InputFamily L 0, let bits := false :: (dictionary (L 0)).map (emptyFlags D)
      imageValue 0 (dataFiles D) z.files.2.1 = bits ∧ onlineSearch c a D = (0,bits) ∧
      RunsLinked z D (0,bits)) ∧
    ∀ m (D : InputFamily L m), Gamma h _ (inputFamily D) → ∀ x : Fin m, x.val = 0 →
      let i := codeIndex c a x (sendInput D)
      let u := onlineSearch c a D
      i ≤ k ∧ FirstPass S (inputFamily D) i ∧
      PortReport (S k) c x D k (imageValue m (dataFiles D) z.files.2.1).reverse ∧
      Published c a x D h r k k ∧ Published c a x D h r k i ∧
      u.1 = i+1 ∧ PortReport (S i) c x D i u.2.reverse ∧ RunsLinked z D u := by
  intro z S y k b
  obtain ⟨pass,common,excl,fixed,empty,nonempty⟩ := trial_compiler c a r h
  refine ⟨pass,common,excl,fun j t => compiled_steps _ _ t,fun m D => (fixed m D).1,?_,?_⟩
  · intro D bits
    have eq := (online_empty c a (compileSteps (requestTrial c a) (k+1)) D k).1
    refine ⟨(empty D).1,eq,?_⟩
    change RunsLinked z D (0,false :: (dictionary (L 0)).map (emptyFlags D))
    rw [← eq]
    exact runs_linked c a z.files D 0 (Nat.zero_le _) ((empty_test c a _ _).mpr rfl)
      (fun _ l => by omega)
  intro m D mem x eq i u
  obtain ⟨l,t,v,p,q,_⟩ := nonempty m D mem x eq
  obtain ⟨j,d,_⟩ := online_nonempty c a (compileSteps (requestTrial c a) (k+1)) D x eq l
  obtain ⟨ok,first⟩ := least_request c a D x eq
  exact ⟨l,t,v,p,q,j,d,runs_linked c a z.files D (i+1) (Nat.succ_le_succ l) ok first⟩

end SparseFO
