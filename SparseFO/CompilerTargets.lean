module
public import SparseFO.PrintedCompiler

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} [Encodable (Σ n, L n)] [Fintype (PositiveSymbols L)]
    [Encodable (PositiveSymbols L)] (c : SymbolIndex L) (h : LadderBook L)
    {w : ℕ} (a : Fits L w)

omit [Encodable (PositiveSymbols L)] in
theorem exclusion_replay (S : SchemeData L) (r : ℕ) :
    ∃ s k, SearchRun c h (SchemeMinorGoals S r) s = some k ∧ ∀ g, SameReplies h g s →
      SearchRun c g (SchemeMinorGoals S r) s = some k ∧
        ∀ X D, Gamma g X D → Interp D (LocalOK S.desc) Empty.elim →
        ¬ CliqueMinor ((BuiltHost S.desc D).binary ()) r (k+2) := by
  have ban (b : LadderBook L) :
      ∃ k, ∀ X D, Gamma b X D → ¬ Interp D (SchemeMinorGoals S r k) Empty.elim := by
    obtain ⟨n,t,b⟩ := exclusion_sentence S.desc b r
    exact ⟨n-2,by unfold SchemeMinorGoals MinorGoals; rw [Nat.sub_add_cancel t]; exact b⟩
  obtain ⟨s,k,b,t⟩ := finite_replay c h _ ban
  refine ⟨s,k,b,fun g e => ⟨(t g e).1,?_⟩⟩
  intro X D m ok f
  have := m.1
  exact (t g e).2 X D m ⟨ok,(host_minor_test S.desc D r _).mpr f⟩

omit [Encodable (PositiveSymbols L)] in
theorem printed_exclusions (S : ℕ → SchemeData L) (r m : ℕ) :
    ∃ stages orders : Fin (m+1) → ℕ,
      (∀ j : Fin (m+1), SearchRun c h (SchemeMinorGoals (S j) r) (stages j) = some (orders j)) ∧
      ∀ g, (∀ i < univ.sup (fun j => StageLimit (stages j)),
          Replies h (PrintedQuestions L) i = Replies g (PrintedQuestions L) i) →
        (∀ j : Fin (m+1), SearchRun c g (SchemeMinorGoals (S j) r) (stages j) = some (orders j)) ∧
        (∀ X D, Gamma g X D → ∀ j : Fin (m+1), PassesAt S D j →
          ¬ CliqueMinor ((IndexedHost S D j).binary ()) r (univ.sup orders + 2)) := by
  choose s k hit t using fun j : Fin (m+1) => exclusion_replay c h (S j) r
  refine ⟨s,k,hit,?_⟩
  intro g agree
  have bound (j : Fin (m+1)) := t j g (fun i lt => agree i (lt_of_lt_of_le lt
    (le_sup (f := fun j => StageLimit (s j)) (mem_univ j))))
  exact ⟨fun j => (bound j).1,fun X D mem j ok bad =>
    (bound j).2 X D mem ok (minor_order (Nat.add_le_add_right (le_sup (mem_univ j)) 2) bad)⟩

theorem prefix_success :
    ∃ s k, SearchRun c h (CounterexampleTo (UniversalSchedule a)) s = some k ∧
      ∀ g, SameReplies h g s → ∀ (X : Type) [DecidableEq X] (H : FiniteTable X),
      Gamma g X (DecodedModel c (TableModel H)) →
      (∃ i ≤ k, TableScan H (SearchCode c (UniversalSchedule a)) (k+1) = some i ∧
        FirstPass (UniversalSchedule a) (DecodedModel c (TableModel H)) i) ∧
      PrefixWork H (SearchCode c (UniversalSchedule a)) (k+1) ≤
        PrefixWeight (SearchCode c (UniversalSchedule a)) (k+1) *
        (H.data.length+1)^PrefixDepth (SearchCode c (UniversalSchedule a)) (k+1) := by
  obtain ⟨s,k,hit,u⟩ := printed_cutoff c h a
  refine ⟨s,k,hit,?_⟩
  intro g e X _ H m
  refine ⟨?_,prefix_cost _ _ _⟩
  have test (i) : (CheckCode H (SearchCode c (UniversalSchedule a) i) []).1 = true ↔
      PassesAt (UniversalSchedule a) (DecodedModel c (TableModel H)) i :=
    (check_code H _ _).trans (closed_code _ _ _)
  rcases scan_index test (k+1) with ⟨_,bad⟩|⟨i,l,f,b⟩
  · exact (bad k (Nat.lt_succ_self _) ((u g e).2 _ _ m)).elim
  exact ⟨i,Nat.le_of_lt_succ l,f,b⟩

theorem universal_halt {X : Type} [DecidableEq X] (H : FiniteTable X) :
    ∃ j, FirstPass (UniversalSchedule a) (DecodedModel c (TableModel H)) j ∧
      ∀ s > j, TableScan H (SearchCode c (UniversalSchedule a)) s = some j :=
  table_scan_halts H c _ a (schedule_products a)

end
end SparseFO
