module
public import SparseFO.ReaderFiles

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    [Fintype (L 0)] [Encodable (L 0)] [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    (c : SymbolIndex L) {w m : ℕ} (a : Fits L w)

variable (r : ℕ) (h : LadderBook L)

theorem trial_compiler :
    let z := getTrials c a r (QueryReplies h) (trial_termination c a r h)
    let S := UniversalSchedule a
    let y := parsePlans z.1
    let k := y.1.1
    let b := y.1.2
    (∀ X D, Gamma h X D → PassesAt S D k) ∧
    CommonDecoder S k (Gamma h) ∧
    (∀ X D, Gamma h X D → ∀ i ≤ k, PassesAt S D i →
      ¬ CliqueMinor ((BuiltHost (S i).desc D).binary ()) r b) ∧
    (∀ m (D : InputFamily L m), let d := dataFiles D
      fileTime m d z.2.1 ≤ y.2.1.atSize m ∧ inspectTicks m d (k+2) z.2.2 ≤ y.2.2.atSize m) ∧
    (∀ D : InputFamily L 0, let d := dataFiles D
      let bits := false :: (dictionary (L 0)).map (emptyFlags D)
      imageValue 0 d z.2.1 = bits ∧ inspectTrials 0 d (k+2) z.2.2 = bits) ∧
    ∀ m (D : InputFamily L m), Gamma h _ (inputFamily D) → ∀ x : Fin m, x.val = 0 →
      let d := dataFiles D
      let i := codeIndex c a x (sendInput D)
      i ≤ k ∧ FirstPass S (inputFamily D) i ∧
      PortReport (S k) c x D k (imageValue m d z.2.1).reverse ∧ Published c a x D h r k k ∧
      Published c a x D h r k i ∧
      ∀ tail t, k+2 ≤ t →
        PortReport (S i) c x D i (inspectTrials m d t (z.2.2 ++ tail)).reverse ∧
          inspectTicks m d t (z.2.2 ++ tail) ≤ y.2.2.atSize m := by
  rw [get_trials]
  dsimp only [writeTrials]
  rw [parse_plans]
  let k := Cutoff c h a
  obtain ⟨v,dec,_,sh⟩ := executable_decoder c h a r
  refine ⟨v,dec _ (fun _ _ m _ => m),sh,?_,?_,?_⟩
  · intro m D
    let d := dataFiles D
    have y := inspect_exact (m := m) (d := d) (searchFiles c a k)
    rw [search_frames] at y
    exact ⟨(image_prices c a D k).1,y.2.le.trans (trials_plan (data_space a D) _)⟩
  · intro D
    let d := dataFiles D
    have y := inspect_exact (m := 0) (d := d) (searchFiles c a k)
    rw [search_frames] at y
    have eq := y.1.trans (search_value c a D k)
    exact ⟨marker_image _ D,eq.trans (marker_image _ D)⟩
  intro m D mem x z
  let i := codeIndex c a x (sendInput D)
  have f := code_index c a x D
  have p := v _ _ mem
  have l : i ≤ k := f.2 _ p
  refine ⟨l,f,fixed_word c a x D z k,published_file c a x D h r mem le_rfl p,
    published_file c a x D h r mem l f.1,?_⟩
  intro tail t t'
  obtain ⟨b,u⟩ := prefix_timing c a D k (search_hit c a D x z p le_rfl)
  obtain ⟨e,g⟩ := u tail t t'
  exact ⟨e.symm ▸ local_word c a x D z f l,g.le.trans b⟩

end SparseFO
