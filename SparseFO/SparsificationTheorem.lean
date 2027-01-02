module
public import SparseFO.LocalSearchTheorem

@[expose] public section
open Function Finset
namespace SparseFO

variable [PagePlan]

variable {L : ℕ → Type} [ShelfKeys L] {K : Structures L} {k m : ℕ} (a : Fits L (k+1))

theorem decision_ledger (D : InputFamily L m) {p : Bare L Empty} (w : Wiring p) :
    let r := encodeInput a D
    DecisionTrace w (rackReader a r.1) r.2 := by
  obtain ⟨_,_,h⟩ := decision_time a w (bounded_input L m) one_pos
  exact (h m D ⟨inferInstance,le_of_eq (Nat.card_fin _)⟩ _
    (produced a _ (deck_aligned _) D)).1

/-- Theorem A with a = k+2. Both algorithms are fixed before K. The
functions computing the reader, cutoff, exclusions, size and time
constants take numerical replies. No class parameters appear in the
programs that process a finite input. -/
theorem theorem_A (fin : ∀ X D, K X D → Finite X) (low : HalfStable K) :
    let J := Relabelled K
    let graphs := returnedGraphs a J
    NowhereDense graphs ∧ (∀ X E, graphs X E → Finite X ∧ Simple E) ∧
    (∀ p : Bare L Empty, Nonempty (Wiring p)) ∧
    (∃ b, ValidLadders K b) ∧ (∀ ε : ℝ, 0 < ε → ∃ d, tolerance d ≤ ε) ∧
    ∀ b : ℕ → ℕ, ValidLadders K b →
      Finite (IndexPalette fun i : Fin (selectedCut b a + 2) => rackTags a i) ∧
      (∀ r X E, graphs X E → ¬ CliqueMinor E r (excludedOrder b a r)) ∧
      ∀ m (D : InputFamily L m), J _ (inputFamily D) →
        let r := encodeInput a D
        graphs _ (r.2.graph.binary ()) ∧
        (∃ h : r.1 < selectedCut b a + 2,
          let i : Fin (selectedCut b a + 2) := ⟨r.1,h⟩
          CorrectGraph (FlagHost (S := fun j : Fin (selectedCut b a + 2) =>
            rackTags a j) i r.2.graph r.2.marker) (compiledReader b a) (inputFamily D) r.2.point) ∧
        ∀ (q d : ℕ) (ε : ℝ), tolerance d ≤ ε →
          (r.2.size:ℝ)+EdgeNumber (r.2.graph.binary ()) univ ≤
            outputConstant b a d*((m:ℝ)+2)^(1+ε) ∧
          (∃ t, rackProgram k L a m D r t ∧ (∃ l, shelfTrace k L a m D r l ∧ l ≤ t) ∧
            (wordVisits q m t:ℝ) ≤ encoderConstant b a q d*((m:ℝ)+2)^((k:ℝ)+3+ε) ∧
            ∀ l : ℕ, m^(k+2) ≤ l →
              (wordVisits q m t:ℝ) ≤ encoderConstant b a q d*((l:ℝ)+2)^(1+1/((k:ℝ)+2)+ε)) ∧
          ∀ (p : Bare L Empty) (w : Wiring p),
            DecisionTrace w (rackReader a r.1) r.2 ∧
            (decideInput a w D = true ↔ Interp (inputFamily D) p Empty.elim) ∧
            ∃ t, EvaluationRun a w D (decideInput a w D) t ∧
              (wordVisits q m t:ℝ) ≤ timeConstant b a w q d*((m:ℝ)+2)^((k:ℝ)+3+ε) := by
  intro J graphs
  have g := renamed_stable fin low
  obtain ⟨c,v⟩ := valid_ladders fin low
  refine ⟨fun r => ⟨excludedOrder c a r,fun _ _ => returned_order a c (renamed_valid v) r⟩,
    fun _ _ => returned_simple a,fun p => ⟨sentenceWires p⟩,⟨c,v⟩,fun _ => any_rate,?_⟩
  intro b valid
  have u := renamed_valid valid
  refine ⟨palette_finite (WithEmpty (UniversalSchedule a)) (selectedCut b a+1),
    fun r _ _ => returned_order a b u r,?_⟩
  intro m D mem r
  refine ⟨⟨m,D,mem,Equiv.refl _,fun _ _ => Iff.rfl⟩,returned_reader a b u D mem,?_⟩
  intro q d ε slack
  obtain ⟨t,run,time,dense⟩ := effective_time b a g.fin u D mem q d slack
  refine ⟨returned_size a b u D mem d slack,⟨t,run,shelf_trace a run,time,dense⟩,?_⟩
  intro p w
  obtain ⟨rates,truth⟩ := effective_decision b a g.fin u D mem q d slack w
  exact ⟨decision_ledger a D w,truth,rates.2⟩

end SparseFO
