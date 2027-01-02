module
public import SparseFO.IndexMachine

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    [Fintype (L 0)] [Encodable (L 0)] [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    (c : SymbolIndex L) {w m : ℕ} (a : Fits L w)

theorem stable_online (setup : ℕ → ℕ) {K : Structures L} (fin : ∀ X D, K X D → Finite X)
    (low : HalfStable K) :
    ∃ (k : ℕ) (B : LoopBound), CommonDecoder (UniversalSchedule a) k K ∧
      (∀ D : InputFamily L 0, onlineSearch c a D =
        (0,false :: (dictionary (L 0)).map (emptyFlags D)) ∧ onlineTime c a setup D ≤ B.atSize 0) ∧
      ∀ m (D : InputFamily L m), K _ (inputFamily D) → ∀ x : Fin m, x.val = 0 →
        let i := codeIndex c a x (sendInput D)
        let y := onlineSearch c a D
        i ≤ k ∧ FirstPass (UniversalSchedule a) (inputFamily D) i ∧ y.1 = i+1 ∧
        PortReport (UniversalSchedule a i) c x D i y.2.reverse ∧ onlineTime c a setup D ≤ B.atSize m := by
  obtain ⟨g,sub⟩ := stable_envelope (half_to_bounds fin low)
  let k := Cutoff c g a
  have z := cutoff_valid c g a
  refine ⟨k,onlinePlan c a setup k,common_decoder z (fun _ _ t p => sub _ _ p t),
    fun D => online_empty c a setup D k,?_⟩
  intro m D mem x eq
  have f := code_index c a x D
  have l := f.2 k (z _ _ (sub _ _ ⟨x⟩ mem))
  exact ⟨l,f,online_nonempty c a setup D x eq l⟩

variable {M : IndexMachine} (e : Generates M (requestTrial c a))

theorem machine_stops (D : InputFamily L m) :
    StopsAt (advanceTrial (generatedBy e) m (dataFiles D)) 0 := by
  rw [generated_by]
  exact request_stops c a D

def machineSearch (D : InputFamily L m) :=
  runSearch (generatedBy e) m (dataFiles D) (machine_stops c a e D)

def machineTime (D : InputFamily L m) :=
  searchWork (movesBy e) (generatedBy e) m (dataFiles D) (machine_stops c a e D)

theorem machine_search (D : InputFamily L m) :
    machineSearch c a e D = onlineSearch c a D ∧
    machineTime c a e D = onlineTime c a (movesBy e) D := by
  unfold machineSearch machineTime
  generalize_proofs u
  revert u
  rw [generated_by]
  exact fun _ => ⟨rfl,rfl⟩

end SparseFO
