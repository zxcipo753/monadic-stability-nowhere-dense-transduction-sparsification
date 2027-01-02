module
public import SparseFO.DirectClock
public import SparseFO.MillCompiler
public import SparseFO.StableMill

@[expose] public section
open Function Finset
namespace SparseFO


variable {L : ℕ → Type} [Fintype (SymbolSet L)]
    [Fintype (L 0)] [Encodable (L 0)] [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    (c : SymbolIndex L) {w s : ℕ} (a : Fits L w) (e : SymbolSet L ≃ Fin s)

/-- One instruction interpreter starts at a numerical index. The bound
in the compiler output covers precisely the executions of DirectTrace,
for any order in which the finite table entries are visited. -/
theorem operational_compiler :
    letI := canonicalIndex e
    letI := canonicalReader e
    let M := uniformMill c a
    (∀ plan i t z, Issues c a plan i t z ↔ t = M.moves i ∧ z = requestTrial c a i) ∧
    (∀ plan i, ∃ j, ReachesOutput (trialDelivery plan) (indexEntry c a i) j (requestTrial c a i) ∧
      1+j ≤ M.moves i) ∧
    (∀ plan m (D : InputFamily L m) t y,
      DirectTrace c a plan m (dataFiles D) 0 t y ↔ t = millTime c a D ∧ y = millSearch c a D) ∧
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
  refine ⟨issues c a,?_,fun plan _ D => direct_run c a plan D,
    fun r h => ⟨mill_replay c a r h,mill_compiler c a r h⟩⟩
  intro plan i
  obtain ⟨d,p,g⟩ := (issues c a plan i _ _).mpr ⟨rfl,rfl⟩
  obtain ⟨n,t,h⟩ := delivered_path p rfl
  exact ⟨n,t,by omega⟩

end SparseFO
