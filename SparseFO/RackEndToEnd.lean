module
public import SparseFO.RackComparison

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} [ShelfKeys L] {k m : ℕ} (a : Fits L (k+1))
    (σ : MaskDeck (k+2)) (ok : AlignedMasks σ) {p : Bare L Empty} (d : Wiring p)

def produceRack (ok : AlignedMasks σ) (D : InputFamily L m) : RackOutput a m :=
  (encodeRacks σ ok k le_rfl L a m D).val

variable [PagePlan]

include ok in
theorem produce_run (D : InputFamily L m) :
    ∃ t, rackProgram k L a m D (produceRack a σ ok D) t :=
  by
    obtain ⟨r,t,h,_⟩ := rack_halts a D
    obtain ⟨v,g⟩ := (encodeRacks σ ok k le_rfl L a m D).property
    have eq := program_comparison a g h
    exact ⟨t,by rw [produceRack,eq]; exact h⟩

include ok in
omit [PagePlan] in
theorem produced (D : InputFamily L m) :
    Represents a D (produceRack a σ ok D) := by
  obtain ⟨_,g⟩ := produce_run a σ ok D
  exact rack_sound a g

def evaluateRack (ok : AlignedMasks σ) (d : Wiring p) (D : InputFamily L m) : Bool :=
  let r := produceRack a σ ok D
  let R := rackReader a r.1
  let x := returnedView r.2 r.2.point
  have s := view_simple (returned_view r.2 r.2.point (simple_result a (produced a σ ok D)))
  let ink := copyColors x.colors (copyBack x.positions)
    (fun j i => decide (i ∈ (Empty.elim j : Finset (Fin m))))
  useView x s (testNumbers (rackTags a r.1)) (decisionFeed d R ()).result ink

include ok in
theorem evaluation_run (D : InputFamily L m) :
    ∃ t, EvaluationRun a d D (evaluateRack a σ ok d D) t := by
  obtain ⟨t,run⟩ := produce_run a σ ok D
  let r := produceRack a σ ok D
  have v := returned_view r.2 r.2.point (simple_result a (produced a σ ok D))
  refine ⟨_,r,t,run,?_,rfl⟩
  dsimp only [evaluateRack]
  rw [use_view _ _ v]
  dsimp only [rackAnswer,decideOnRack,mountBank,shelfReplies,shelfAsk,shelfPage]
  rw [← v.2.1,← v.2.2.1]
  rfl

include ok in
omit [PagePlan] in
theorem rack_truth (D : InputFamily L m) :
    evaluateRack a σ ok d D = true ↔ Interp (inputFamily D) p Empty.elim := by
  obtain ⟨_,h⟩ := evaluation_run a σ ok d D
  exact evaluate_any a d D h

include ok in
theorem fast_search (K : Structures L) (fin : ∀ X D, K X D → Finite X) (low : HalfStable K) :
    let A := UniversalSchedule a
    let c := shelfIndex L
    ∃ (cut : ℕ) (B : LoopBound), CommonDecoder A cut K ∧ NowhereDense (RackFamily a K) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧
        ∀ m (D : InputFamily L m), K _ (inputFamily D) →
          let r := produceRack a σ ok D
          (millSearch c a D).1 = r.1 ∧ millTime c a D ≤ B.atSize m ∧
          Represents a D r ∧ CommonReadout a cut D r ∧
          RackFamily a K _ (r.2.graph.binary ()) ∧ Simple (r.2.graph.binary ()) ∧
          (r.2.size:ℝ)+EdgeNumber (r.2.graph.binary ()) univ ≤ M*((m:ℝ)+2)^(1+ε) ∧
          ∃ t, rackProgram k L a m D r t ∧ (t:ℝ) ≤ C*((m:ℝ)+2)^((k:ℝ)+3+ε) := by
  intro A c
  have q : StableInput K := ⟨fin,low⟩
  obtain ⟨cut,B,common,empty,full⟩ := stable_mill c a fin low
  refine ⟨cut,B,common,rack_sparse a q,?_⟩
  intro ε pos
  obtain ⟨C,u,b⟩ := all_rack_times a q pos
  obtain ⟨M,v,size⟩ := rack_total a q pos
  refine ⟨C,M,u,v,?_⟩
  intro m D mem r
  obtain ⟨t,h⟩ := produce_run a σ ok D
  have rep := produced a σ ok D
  obtain ⟨g,s⟩ := rack_graph mem rep
  refine ⟨rack_direct a h,?_,rep,rack_readout a common mem rep,g,s,size _ _ mem _ _ rep,
    t,h,b _ D mem _ t h⟩
  cases m with
  | zero => exact (empty D).2
  | succ m => exact (full _ D mem 0 rfl).2.2.2.2

include ok in
theorem fast_evaluation (K : Structures L) (fin : ∀ X D, K X D → Finite X) (low : HalfStable K)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m (D : InputFamily L m), K _ (inputFamily D) →
      let v := evaluateRack a σ ok d D
      (v = true ↔ Interp (inputFamily D) p Empty.elim) ∧
      ∃ t, EvaluationRun a d D v t ∧ (t:ℝ) ≤ C*((m:ℝ)+2)^((k:ℝ)+3+ε) := by
  obtain ⟨C,c,h⟩ := evaluation_time a d ⟨fin,low⟩ pos
  refine ⟨C,c,?_⟩
  intro m D mem v
  obtain ⟨t,r⟩ := evaluation_run a σ ok d D
  obtain ⟨u,b⟩ := h m D mem _ _ r
  exact ⟨u,t,r,b⟩

end SparseFO
