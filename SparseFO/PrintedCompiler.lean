module
public import SparseFO.PrintedQueries
public import SparseFO.UniformDescription
public import SparseFO.PrefixWork

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} [Encodable (Σ n, L n)] (c : SymbolIndex L) (h : LadderBook L)

theorem printed_model (p : Bare L Empty) :
    HasModel (OracleTheory (BoundRules c (PrintedQuestions L)) (Replies h (PrintedQuestions L))
      (ClosedCode c p)) ↔ ∃ X D, PrintedTheory h X D ∧ Interp D p Empty.elim := by
  constructor
  · rintro ⟨X,H,g⟩
    exact ⟨X,DecodedModel c H,⟨⟨H.point⟩,fun i => (closed_code _ _ _).mp (g (i+1) _ rfl)⟩,
      (closed_code c H _).mp (g 0 _ rfl)⟩
  rintro ⟨X,D,mem,t⟩
  obtain ⟨x⟩ := mem.1
  let H := NumberedModel c D x
  have e : DecodedModel c H = D := numbered_model c D x
  refine ⟨X,H,?_⟩
  rintro (_|i) z eq
  · cases eq
    exact (closed_code c H _).mpr (by rw [e]; exact t)
  cases eq
  exact (closed_code c H _).mpr (by rw [e]; exact mem.2 i)

abbrev SearchRun (p : ℕ → Bare L Empty) (s : ℕ) :=
  TheoryRun c (PrintedQuestions L) h p s

def SameReplies (h g : LadderBook L) (s : ℕ) := ∀ i < StageLimit s,
  Replies h (PrintedQuestions L) i = Replies g (PrintedQuestions L) i

theorem finite_replay (p : ℕ → Bare L Empty)
    (ok : ∀ b : LadderBook L, ∃ k, ∀ X D, Gamma b X D → ¬ Interp D (p k) Empty.elim) :
    ∃ s k, SearchRun c h p s = some k ∧ ∀ g, SameReplies h g s →
      SearchRun c g p s = some k ∧ (∀ X D, Gamma g X D → ¬ Interp D (p k) Empty.elim) := by
  obtain ⟨b,sub⟩ := stable_envelope (printed_stability h)
  obtain ⟨k,ban⟩ := ok b
  have no : ¬ HasModel (OracleTheory (BoundRules c (PrintedQuestions L))
      (Replies h (PrintedQuestions L)) (ClosedCode c (p k))) := by
    rw [printed_model]
    exact fun ⟨_,_,mem,t⟩ => ban _ _ (sub _ _ mem.1 mem) t
  obtain ⟨s,j,t⟩ := oracle_search (BoundRules c (PrintedQuestions L))
    (Replies h (PrintedQuestions L)) (ClosedCode c ∘ p) ⟨k,no⟩
  refine ⟨s,j,(t _ (fun _ _ => rfl)).1,?_⟩
  intro g agree
  obtain ⟨hit,bad⟩ := t (Replies g (PrintedQuestions L)) agree
  exact ⟨hit,fun X D mem a => bad ((printed_model c g (p j)).mpr ⟨X,D,printed_contains mem,a⟩)⟩

variable [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)] {w : ℕ} (a : Fits L w)

theorem scheduled_description (b : LadderBook L) :
    ∃ k, ∀ X D, Gamma b X D → PassesAt (UniversalSchedule a) D k := by
  have : ∀ n, Countable (L n) := fun n =>
    Function.Injective.countable (f := fun x : L n => (⟨n,x⟩ : Σ n, L n)) (by
      intro i j e; cases e; rfl)
  obtain ⟨G,⟨z,t⟩,pass⟩ := gamma_description L b
  obtain ⟨k,e⟩ := schedule_parse a t
  subst G
  exact ⟨k,pass⟩

theorem printed_cutoff :
    ∃ s k, SearchRun c h (CounterexampleTo (UniversalSchedule a)) s = some k ∧
      ∀ g, SameReplies h g s →
        SearchRun c g (CounterexampleTo (UniversalSchedule a)) s = some k ∧
        ∀ X D, Gamma g X D → PassesAt (UniversalSchedule a) D k := by
  have ok (b : LadderBook L) := scheduled_description a b
  obtain ⟨s,k,t,r⟩ := finite_replay c h (CounterexampleTo (UniversalSchedule a))
    (fun b => ⟨(ok b).choose,fun X D mem x => x ((ok b).choose_spec X D mem)⟩)
  exact ⟨s,k,t,fun g e => ⟨(r g e).1,fun X D m => not_not.mp ((r g e).2 X D m)⟩⟩

end
end SparseFO
