module
public import SparseFO.TrialCompiler

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    [Fintype (L 0)] [Encodable (L 0)] [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    (c : SymbolIndex L) {w m : ℕ} (a : Fits L w)

variable (r : ℕ) (h : LadderBook L)

theorem trial_reader :
    let z := getTrials c a r (QueryReplies h) (trial_termination c a r h)
    let S := UniversalSchedule a
    let k := (parsePlans z.1).1.1
    (∀ X D, Gamma h X D → Interp D (LocalOK (trialDescription a z).desc) Empty.elim) ∧
    ∀ m (D : InputFamily L m), Gamma h _ (inputFamily D) → ∀ x : Fin m, x.val = 0 →
      ∀ i, (i = k ∨ FirstPass S (inputFamily D) i) →
        let t := loadInput c x (sendInput D)
        let F := portHost (S i) c t x
        ∃ e : i ≤ k, CorrectGraph (FlagHost
          (S := fun j : Fin (k+2) => SchemeColors (WithEmpty S j))
          ⟨i+1,Nat.succ_le_succ (Nat.succ_le_succ e)⟩ F Vertex.marker)
          (trialReader a z) (inputFamily D) (portPoint (S i) c t x) := by
  intro z S k
  have a' := trial_compiler c a r h
  refine ⟨a'.1,?_⟩
  intro m D mem x eq i hi t F
  obtain ⟨_,p,_,f,u,_⟩ := a'.2.2.2.2.2 m D mem x eq
  have ok : Published c a x D h r k i := by
    rcases hi with e|e
    · exact e.symm ▸ f
    exact (first_pass_unique e p).symm ▸ u
  obtain ⟨e,_,d,_⟩ := ok
  exact ⟨e,d⟩

theorem stable_trials {K : Structures L} (fin : ∀ X D, K X D → Finite X) (low : HalfStable K) :
    ∃ (k : ℕ) (B : LoopBound), CommonDecoder (UniversalSchedule a) k K ∧
      ∀ m (D : InputFamily L m), K _ (inputFamily D) → ∀ x : Fin m, x.val = 0 →
        let i := codeIndex c a x (sendInput D)
        let d := dataFiles D
        i ≤ k ∧ FirstPass (UniversalSchedule a) (inputFamily D) i ∧
          ∀ t ≥ i, let q := searchFiles c a t
            PortReport (UniversalSchedule a i) c x D i (inspectTrials m d (t+2) q.bytes).reverse ∧
            inspectTicks m d (t+2) q.bytes ≤ B.atSize m := by
  obtain ⟨g,sub⟩ := stable_envelope (half_to_bounds fin low)
  let k := Cutoff c g a
  have z := cutoff_valid c g a
  refine ⟨k,searchLimit c a k,common_decoder z (fun _ _ t p => sub _ _ p t),?_⟩
  intro m D mem x eq i d
  obtain ⟨f,_,v⟩ := search_stops c a D x eq
  have l : i ≤ k := f.2 k (z _ _ (sub _ _ ⟨x⟩ mem))
  have h := inspect_exact (m := m) (d := d) (searchFiles c a k)
  rw [search_frames] at h
  have j := (v k l).2.symm.trans h.2
  refine ⟨l,f,?_⟩
  intro t u q
  exact ⟨(v t u).1,((v t u).2.trans j).le.trans (trials_plan (data_space a D) _)⟩

end SparseFO
