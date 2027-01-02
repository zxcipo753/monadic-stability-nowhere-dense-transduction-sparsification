module
public import SparseFO.RackCoefficients
public import SparseFO.PackedExclusion

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} [ShelfKeys L] {k m : ℕ} (a : Fits L (k+1))
    (h : LadderBook L) (r : ℕ)

def rackCut := Cutoff (shelfIndex L) h a

def rackBan := ShallowLimit (shelfIndex L) h a r (rackCut a h)

theorem rack_ban {D : InputFamily L m} (g : Nonempty (Fin m) → Gamma h _ (inputFamily D))
    {q : RackOutput a m} (rep : Represents a D q) :
    ¬ CliqueMinor (q.2.graph.binary ()) r (rackBan a h r) := by
  obtain ⟨j,H⟩ := q
  obtain ⟨e,_,_,_,adj⟩ := rep.2
  intro bad
  have minor := minor_push e.injective (fun x y t => (adj x y).mp t) bad
  change Selected (UniversalSchedule a) (inputFamily D) j ∧ _ at rep
  rcases rep.1 with ⟨empty,rfl⟩|⟨ne,i,first,rfl⟩
  · let T := (WithEmpty (UniversalSchedule a) 0).desc
    have : IsEmpty (QNode T.book (inputFamily D)) :=
      ⟨fun x => empty.false ((code_onto T.book x).choose T.book.first)⟩
    exact (empty_host (LocalFacts T (inputFamily D)) r).2
      (minor_order (by unfold rackBan ShallowLimit; omega) minor)
  have le := first.2 _ (cutoff_valid (shelfIndex L) h a _ _ (g ne))
  exact shallow_valid (shelfIndex L) h a r _ (g ne) le first.1 minor

variable [PagePlan]

/-- The cutoff and depth bound obtained by the proof search are valid
on the numbered output including its marker and its physical edges. -/
theorem physical_certificate {K : Structures L}
    (sub : ∀ X D, K X D → Nonempty X → Gamma h X D) :
    CommonDecoder (UniversalSchedule a) (rackCut a h) K ∧
    (∀ g : LadderBook L, (∀ i < ReplyLimit (shelfIndex L) h a r,
      QueryReplies h i = QueryReplies g i) →
      rackCut a h = rackCut a g ∧ rackBan a h r = rackBan a g r) ∧
    ∀ m (D : InputFamily L m), K _ (inputFamily D) →
      ∀ q t, rackProgram k L a m D q t →
        CommonReadout a (rackCut a h) D q ∧
        ¬ CliqueMinor (q.2.graph.binary ()) r (rackBan a h r) := by
  have c := common_decoder (cutoff_valid (shelfIndex L) h a) sub
  exact ⟨c,certificate_replay (shelfIndex L) h a r,fun _ _ mem _ _ run =>
    ⟨rack_readout a c mem (rack_sound a run),rack_ban a h r (sub _ _ mem) (rack_sound a run)⟩⟩

end SparseFO
