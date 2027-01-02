module
public import SparseFO.RackRates

@[expose] public section
open Function Finset
namespace SparseFO

variable [PagePlan]

variable {L : ℕ → Type} [ShelfKeys L] {k m : ℕ} (a : Fits L (k+1))

/-- Local search on every input and the accelerated implementation on a
stable family. Both procedures stop at the same index, including at zero. -/
theorem uniform_search :
    (∀ m (D : InputFamily L m), let r := encodeInput a D
      Represents a D r ∧ (millSearch (shelfIndex L) a D).1 = r.1 ∧
      ∃ t, rackProgram k L a m D r t) ∧
    ∀ K : Structures L, (∀ X D, K X D → Finite X) → HalfStable K →
      ∃ (cut : ℕ) (B : LoopBound),
        CommonDecoder (UniversalSchedule a) cut K ∧ NowhereDense (RackFamily a K) ∧
        ∀ ε : ℝ, 0 < ε → ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧
          ∀ m (D : InputFamily L m), K _ (inputFamily D) →
            let r := encodeInput a D
            (millSearch (shelfIndex L) a D).1 = r.1 ∧ millTime (shelfIndex L) a D ≤ B.atSize m ∧
            Represents a D r ∧ CommonReadout a cut D r ∧
            RackFamily a K _ (r.2.graph.binary ()) ∧ Simple (r.2.graph.binary ()) ∧
            (r.2.size:ℝ)+EdgeNumber (r.2.graph.binary ()) univ ≤ M*((m:ℝ)+2)^(1+ε) ∧
            ∃ t, rackProgram k L a m D r t ∧ (t:ℝ) ≤ C*((m:ℝ)+2)^((k:ℝ)+3+ε) := by
  refine ⟨?_,fast_search a _ (deck_aligned _)⟩
  intro m D r
  obtain ⟨t,run⟩ := produce_run a _ (deck_aligned _) D
  exact ⟨rack_sound a run,rack_direct a run,t,run⟩

variable {p : Bare L Empty} (w : Wiring p)

omit [PagePlan] in
theorem decide_input (D : InputFamily L m) :
    decideInput a w D = true ↔ Interp (inputFamily D) p Empty.elim :=
  rack_truth a _ (deck_aligned _) w D

theorem uniform_time {K : Structures L} (fin : ∀ X D, K X D → Finite X) (low : HalfStable K)
    (q : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∃ C, ∀ m (D : InputFamily L m), K _ (inputFamily D) →
      Rated a w q ε C D ∧ (decideInput a w D = true ↔ Interp (inputFamily D) p Empty.elim) := by
  obtain ⟨d,h⟩ := any_rate pos
  obtain ⟨C,u⟩ := priced_family a w (tolerance_range (nextPrecision (k+3) d)).1 K ⟨fin,low⟩
  exact ⟨_,fun m D mem => ⟨rated_input a w q d C h (u ⟨m,D⟩ mem),decide_input a w D⟩⟩

/-- A finite dependency statement for numerical ladder replies. The
price and the limit on replies apply simultaneously to every class
consistent with those replies, including inputs of order zero. -/
theorem uniform_replies (q d r : ℕ) (h : LadderBook L) :
    ∃ N, ∀ g : LadderBook L, (∀ i < N, QueryReplies h i = QueryReplies g i) →
      rackCut a h = rackCut a g ∧ rackBan a h r = rackBan a g r ∧
      ∀ K : Structures L, (∀ X D, K X D → Nonempty X → Gamma g X D) →
        CommonDecoder (UniversalSchedule a) (rackCut a h) K ∧
        ∀ m (D : InputFamily L m), K _ (inputFamily D) →
          let H := encodeInput a D
          CommonReadout a (rackCut a h) D H ∧
          (¬ CliqueMinor (H.2.graph.binary ()) r (rackBan a h r)) ∧
          Rated a w q (tolerance d) (wordCoefficient q (nextPrecision (k+3) d) N) D := by
  obtain ⟨C,c⟩ := finite_prices a w (QueryReplies h) (tolerance_range (nextPrecision (k+3) d)).1
  let R := ReplyLimit (shelfIndex L) h a r
  refine ⟨max C R,?_⟩
  intro g e
  have eq : rackCut a h = rackCut a g ∧ rackBan a h r = rackBan a g r :=
    certificate_replay (shelfIndex L) h a r g (fun _ i => e _ (i.trans_le (le_max_right _ _)))
  refine ⟨eq.1,eq.2,?_⟩
  intro K sub
  rw [eq.1,eq.2]
  obtain ⟨reader,_,ok⟩ := physical_certificate a g r sub
  refine ⟨reader,?_⟩
  intro m D mem H
  obtain ⟨t,v⟩ := produce_run a _ (deck_aligned _) D
  obtain ⟨read,ban⟩ := ok _ _ mem _ t v
  have price := c (QueryReplies g) (fun _ i => e _ (i.trans_le (le_max_left _ _)))
    m D (under_replies (sub _ _ mem))
  exact ⟨read,ban,rated_input a w q d _ le_rfl
    (larger_prices a w _ (le_max_left _ _) _ price)⟩

end SparseFO
