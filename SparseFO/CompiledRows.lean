module
public import SparseFO.PackedRun

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} [Fintype (L 0)] [Fintype (PositiveSymbols L)]
    [Encodable (Σ n, L n)] [Encodable (PositiveSymbols L)]
    (c : SymbolIndex L) (h : LadderBook L)
    {w : ℕ} (a : Fits L w)

/-- The first passing index selects one member of the common reader.
Both the graph and its distinguished vertices are evaluated on saved rows. -/
def CheckedRows (S : ℕ → SchemeData L) (k r m : ℕ) (g : LadderBook L) :=
  ∀ (X : Type) [DecidableEq X] (H : FiniteTable X), Gamma g X (SuppliedData c H) →
    ∃ i : Fin (k+1), TableScan H (SearchCode c S) (k+1) = some i.val ∧
      FirstPass S (SuppliedData c H) i ∧
      ∀ (p : ∀ j : Fin (k+1), LayoutCode (S j).slots) (n : ℕ)
        (e : CandidateOrder (S i).tags (S i).slots X n),
        CorrectGraph (FlaggedRows c S k i p H e) (SharedReader S k) (SuppliedData c H)
          (Vertex.base ∘ DesignatedRow (S i).desc c H (p i) e) ∧
        Simple ((FlaggedRows c S k i p H e).binary ()) ∧
        ¬ CliqueMinor ((FlaggedRows c S k i p H e).binary ()) r m ∧
        ScanRenderVisits c S k i p H e ≤ (ScanRenderBudget c S k p).atSize H.data.length

theorem compiled_rows (r : ℕ) :
    let S := UniversalSchedule a
    ∃ s k, SearchRun c h (CounterexampleTo S) s = some k ∧
      ∃ t b : Fin (k+1) → ℕ, ∀ g,
        (∀ i < max (StageLimit s) (univ.sup fun j => StageLimit (t j)),
          Replies h (PrintedQuestions L) i = Replies g (PrintedQuestions L) i) →
        SearchRun c g (CounterexampleTo S) s = some k ∧
        (∀ j : Fin (k+1), SearchRun c g (SchemeMinorGoals (S j) r) (t j) = some (b j)) ∧
        (∀ X D, Gamma g X D → PassesAt S D k) ∧
        CheckedRows c S k r (univ.sup b + 2) g := by
  let S := UniversalSchedule a
  obtain ⟨s,k,hit,u⟩ := printed_cutoff c h a
  obtain ⟨t,b,_,v⟩ := printed_exclusions c h S r k
  refine ⟨s,k,hit,t,b,?_⟩
  intro g agree
  obtain ⟨res,all⟩ := u g (fun _ e => agree _ (lt_of_lt_of_le e (le_max_left _ _)))
  obtain ⟨runs,ban⟩ := v g (fun _ e => agree _ (lt_of_lt_of_le e (le_max_right _ _)))
  refine ⟨res,runs,all,?_⟩
  intro X _ H mem
  obtain ⟨l,first,scan⟩ := universal_halt c a H
  have lt : l < k+1 := Nat.lt_succ_of_le (first.2 _ (all _ _ mem))
  let i : Fin (k+1) := ⟨l,lt⟩
  refine ⟨i,scan _ lt,first,?_⟩
  intro p n e
  exact ⟨flagged_correct c S k i p H e first.1,graph_simple _,
    packed_exclusion (S i).desc c H (p i) e (ban _ _ mem i first.1),
    scan_render_cost c S k i p H e⟩

end
end SparseFO
