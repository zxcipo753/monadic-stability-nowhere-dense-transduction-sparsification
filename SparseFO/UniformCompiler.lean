module
public import SparseFO.MillCompiler
public import SparseFO.StableMill

@[expose] public section
open Function Finset
namespace SparseFO


variable {L : ℕ → Type} [Fintype (SymbolSet L)]
    [Fintype (L 0)] [Encodable (L 0)] [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    (c : SymbolIndex L) {w s : ℕ} (a : Fits L w) (e : SymbolSet L ≃ Fin s)

/-- A finite vocabulary is presented by its occurrence table. No
hypothesis on decoding integers outside the range of a symbol is used.
Both the machine and its cost function precede all class parameters. -/
theorem uniform_generator :
    letI := canonicalIndex e
    letI := canonicalReader e
    let M := uniformMill c a
    (∀ i t z, TrialRun (M.start i) t z ↔ t = M.moves i ∧ z = requestTrial c a i) ∧
    (∀ m (D : InputFamily L m), StopsAt (advanceTrial M.pair m (dataFiles D)) 0) ∧
    ∀ (K : Structures L), (∀ X D, K X D → Finite X) → HalfStable K →
    ∃ (k : ℕ) (B : LoopBound), CommonDecoder (UniversalSchedule a) k K ∧
      (∀ D : InputFamily L 0, millSearch c a D =
        (0,false :: (dictionary (L 0)).map (emptyFlags D)) ∧ millTime c a D ≤ B.atSize 0) ∧
      ∀ m (D : InputFamily L m), K _ (inputFamily D) → ∀ x : Fin m, x.val = 0 →
        let i := codeIndex c a x (sendInput D)
        let y := millSearch c a D
        i ≤ k ∧ FirstPass (UniversalSchedule a) (inputFamily D) i ∧ y.1 = i+1 ∧
        PortReport (UniversalSchedule a i) c x D i y.2.reverse ∧ millTime c a D ≤ B.atSize m := by
  let _ := canonicalIndex e
  let _ := canonicalReader e
  exact ⟨uniform_trials c a,fun _ D => mill_stops c a D,fun _ => stable_mill c a⟩

theorem uniform_compiler :
    letI := canonicalIndex e
    letI := canonicalReader e
    let M := uniformMill c a
    (∀ i t z, TrialRun (M.start i) t z ↔ t = M.moves i ∧ z = requestTrial c a i) ∧
    ∀ (r : ℕ) (h : LadderBook L),
    (∃ t, ∀ b, (∀ i < StageLimit t, b i = QueryReplies h i) →
      (∀ j < t, compileMill c a r b j = none) ∧
      compileMill c a r b t = some (installedMill c a r h)) ∧
    let z := installedMill c a r h
    let S := UniversalSchedule a
    let y := parsePlans z.1
    let k := y.1.1
    let b := y.1.2
    (∀ X D, Gamma h X D → PassesAt S D k) ∧ CommonDecoder S k (Gamma h) ∧
    (∀ X D, Gamma h X D → ∀ i ≤ k, PassesAt S D i →
      ¬ CliqueMinor ((BuiltHost (S i).desc D).binary ()) r b) ∧
    (∀ m (D : InputFamily L m), fileTime m (dataFiles D) z.2.1 ≤ y.2.1.atSize m) ∧
    (∀ D : InputFamily L 0, let bits := false :: (dictionary (L 0)).map (emptyFlags D)
      imageValue 0 (dataFiles D) z.2.1 = bits ∧ millSearch c a D = (0,bits) ∧
      millTime c a D ≤ y.2.2.atSize 0) ∧
    ∀ m (D : InputFamily L m), Gamma h _ (inputFamily D) → ∀ x : Fin m, x.val = 0 →
      let i := codeIndex c a x (sendInput D)
      let u := millSearch c a D
      i ≤ k ∧ FirstPass S (inputFamily D) i ∧
      PortReport (S k) c x D k (imageValue m (dataFiles D) z.2.1).reverse ∧
      Published c a x D h r k k ∧ Published c a x D h r k i ∧
      u.1 = i+1 ∧ PortReport (S i) c x D i u.2.reverse ∧ millTime c a D ≤ y.2.2.atSize m := by
  let _ := canonicalIndex e
  let _ := canonicalReader e
  exact ⟨uniform_trials c a,fun r h => ⟨mill_replay c a r h,mill_compiler c a r h⟩⟩

end SparseFO
