module
public import SparseFO.UniformTrials

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    [Fintype (L 0)] [Encodable (L 0)] [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    (c : SymbolIndex L) {w m : ℕ} (a : Fits L w)

variable [ReadableKey (Σ n, L n)]

theorem stable_mill {K : Structures L} (fin : ∀ X D, K X D → Finite X)
    (low : HalfStable K) :
    ∃ (k : ℕ) (B : LoopBound), CommonDecoder (UniversalSchedule a) k K ∧
      (∀ D : InputFamily L 0, millSearch c a D =
        (0,false :: (dictionary (L 0)).map (emptyFlags D)) ∧ millTime c a D ≤ B.atSize 0) ∧
      ∀ m (D : InputFamily L m), K _ (inputFamily D) → ∀ x : Fin m, x.val = 0 →
        let i := codeIndex c a x (sendInput D)
        let y := millSearch c a D
        i ≤ k ∧ FirstPass (UniversalSchedule a) (inputFamily D) i ∧ y.1 = i+1 ∧
        PortReport (UniversalSchedule a i) c x D i y.2.reverse ∧ millTime c a D ≤ B.atSize m := by
  simp only [mill_search]
  obtain ⟨g,sub⟩ := stable_envelope (half_to_bounds fin low)
  let k := Cutoff c g a
  have z := cutoff_valid c g a
  refine ⟨k,onlinePlan c a (uniformMill c a).moves k,common_decoder z (fun _ _ t p => sub _ _ p t),
    fun D => online_empty c a (uniformMill c a).moves D k,?_⟩
  intro m D mem x eq
  have f := code_index c a x D
  have l := f.2 k (z _ _ (sub _ _ ⟨x⟩ mem))
  exact ⟨l,f,online_nonempty c a (uniformMill c a).moves D x eq l⟩

end SparseFO
