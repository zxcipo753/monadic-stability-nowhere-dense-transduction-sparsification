module
public import SparseFO.DirectHosts

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} [Fintype (PositiveSymbols L)] [Encodable (Σ n, L n)]
    [Encodable (PositiveSymbols L)] [Finite (L 0)] {w : ℕ} (a : Fits L w)

def CommonDecoder (S : ℕ → SchemeData L) (k : ℕ) (K : Structures L) :=
  Finite (IndexPalette (fun i : Fin (k+2) => SchemeColors (WithEmpty S i))) ∧
  NowhereDense (ScheduledHosts S K) ∧
  (∀ Y G, ScheduledHosts S K Y G → Finite Y ∧ Simple G) ∧
  ∀ (X : Type) [Finite X] (D : StructureOn L X), K X D →
    ∃ i : Fin (k+2), DecodedAt S k D i ∧
      ScheduledHosts S K _ ((IndexedHost (WithEmpty S) D i).binary ()) ∧
      ∀ j, Selected S D j → i.val = j

omit [Encodable (Σ n, L n)] [Encodable (PositiveSymbols L)] in
theorem common_decoder {S : ℕ → SchemeData L} {k : ℕ} {h : LadderBook L}
    (ok : ∀ X D, Gamma h X D → PassesAt S D k) {K : Structures L}
    (sub : ∀ X D, K X D → Nonempty X → Gamma h X D) : CommonDecoder S k K := by
  refine ⟨palette_finite _ _,direct_sparse ok sub,fun _ _ => direct_simple,?_⟩
  intro X _ D e
  obtain ⟨i,t,u⟩ := direct_uniform ok sub e
  exact ⟨i,t,u,fun _ => selected_unique t.1⟩

theorem stable_encoder {K : Structures L} (low : SingletonBounds K) :
    ∃ k, CommonDecoder (UniversalSchedule a) k K := by
  obtain ⟨h,sub⟩ := stable_envelope low
  obtain ⟨k,ok⟩ := scheduled_description a h
  exact ⟨k,common_decoder ok (fun _ _ m n => sub _ _ n m)⟩

theorem certified_decoder (c : SymbolIndex L) (h : LadderBook L) :
    ∃ s k, SearchRun c h (CounterexampleTo (UniversalSchedule a)) s = some k ∧
      ∀ g, SameReplies h g s →
        SearchRun c g (CounterexampleTo (UniversalSchedule a)) s = some k ∧
        (∀ X D, Gamma g X D → PassesAt (UniversalSchedule a) D k) ∧
        ∀ K : Structures L, (∀ X D, K X D → Nonempty X → Gamma g X D) →
          CommonDecoder (UniversalSchedule a) k K := by
  obtain ⟨s,k,t,u⟩ := printed_cutoff c h a
  exact ⟨s,k,t,fun g e => ⟨(u g e).1,(u g e).2,fun _ => common_decoder (u g e).2⟩⟩

end
end SparseFO
