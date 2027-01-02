module
public import SparseFO.RackIso

@[expose] public section
open Function Finset
namespace SparseFO

variable [PagePlan]

variable {L : ℕ → Type} [ShelfKeys L] {k m : ℕ} (a : Fits L (k+1))

theorem search_matches (D : InputFamily L m) :
    let r := encodeInput a D
    (millSearch (shelfIndex L) a D).1 = r.1 ∧ Represents a D r ∧
    ∃ t, rackProgram k L a m D r t ∧ (∃ l, shelfTrace k L a m D r l ∧ l ≤ t) ∧
      ∀ u s, rackProgram k L a m D u s → u = r ∧ s = t := by
  obtain ⟨t,h⟩ := produce_run a _ (deck_aligned _) D
  exact ⟨rack_direct a h,rack_sound a h,t,h,shelf_trace a h,
    fun _ _ g => rack_unique k L a _ _ _ _ _ _ g h⟩

/-- Theorem 9.2. Local search, its direct output bits and polynomial,
and the recursive implementation of the very same first pass. -/
theorem theorem_9_2 :
    let c := shelfIndex L
    let S := UniversalSchedule a
    (∀ m (D : InputFamily L m),
      let r := encodeInput a D
      (millSearch c a D).1 = r.1 ∧ Represents a D r ∧
      ∃ t, rackProgram k L a m D r t ∧ (∃ l, shelfTrace k L a m D r l ∧ l ≤ t) ∧
        ∀ u s, rackProgram k L a m D u s → u = r ∧ s = t) ∧
    ∀ K : Structures L, (∀ X D, K X D → Finite X) → HalfStable K →
      let J := Relabelled K
      ∃ (cut : ℕ) (B : LoopBound), CommonDecoder S cut J ∧ NowhereDense (RackFamily a J) ∧
        (∀ D : InputFamily L 0, millSearch c a D =
          (0,false :: (dictionary (L 0)).map (emptyFlags D)) ∧ millTime c a D ≤ B.atSize 0) ∧
        (∀ m (D : InputFamily L (m+1)), J _ (inputFamily D) →
          let i := codeIndex c a 0 (sendInput D)
          let y := millSearch c a D
          i ≤ cut ∧ FirstPass S (inputFamily D) i ∧ y.1 = i+1 ∧
          PortReport (S i) c 0 D i y.2.reverse ∧ millTime c a D ≤ B.atSize (m+1)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
          ∀ m (D : InputFamily L m), J _ (inputFamily D) →
            let r := encodeInput a D
            r.1 < cut+2 ∧ CommonReadout a cut D r ∧
            RackFamily a J _ (r.2.graph.binary ()) ∧ Simple (r.2.graph.binary ()) ∧
            ∃ t, rackProgram k L a m D r t ∧ (t:ℝ) ≤ C*((m:ℝ)+2)^((k:ℝ)+3+ε) := by
  intro c S
  refine ⟨fun _ => search_matches a,?_⟩
  intro K fin low J
  have g := renamed_stable fin low
  obtain ⟨cut,B,decoder,empty,full⟩ := stable_mill c a g.fin g.low
  refine ⟨cut,B,decoder,rack_sparse a g,empty,fun _ D mem => full _ D mem 0 rfl,?_⟩
  intro ε pos
  obtain ⟨C,h,b⟩ := all_rack_times a g pos
  refine ⟨C,h,?_⟩
  intro m D mem r
  obtain ⟨_,rep,t,run,_⟩ := search_matches a D
  have read := rack_readout a decoder mem rep
  obtain ⟨host,s⟩ := rack_graph mem rep
  exact ⟨Exists.elim read (fun h _ => h),read,host,s,t,run,b m D mem r t run⟩

end SparseFO
