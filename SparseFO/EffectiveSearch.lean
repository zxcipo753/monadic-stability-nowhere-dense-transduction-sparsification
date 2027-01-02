module
public import SparseFO.CodeGeneration

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Encodable (Σ n, L n)] (c : SymbolIndex L)

def QueryReplies (h : LadderBook L) (i : ℕ) :=
  AnswerBound h (PrintedQuestions L i)

/-- Each goal and each query is a finite tree of numbered tests. The
numerical oracle is the only argument used to obtain ladder bounds. -/
def runCodes (b : ℕ → ℕ) (goals : ℕ → FormulaCode) :=
  RecordedRun (generatedRules c) b goals

theorem generated_model (h : LadderBook L) (q : FormulaCode) :
    HasModel (OracleTheory (generatedRules c) (QueryReplies h) q) ↔
      ∃ (X : Type) (H : CountModel X), PrintedTheory h X (DecodedModel c H) ∧ CodeSat H q [] := by
  constructor
  · rintro ⟨X,H,g⟩
    exact ⟨X,H,⟨⟨H.point⟩,fun i => (wired_sentence c H (wireForbid i _)).mp
      (g (i+1) _ rfl)⟩,g 0 _ rfl⟩
  rintro ⟨X,H,mem,t⟩
  refine ⟨X,H,?_⟩
  rintro (_|i) z eq
  · cases eq
    exact t
  cases eq
  exact (wired_sentence c H (wireForbid i _)).mpr (mem.2 i)

theorem code_replay (h : LadderBook L) (p : ℕ → Bare L Empty) (goals : ℕ → FormulaCode)
    (good : ∀ k (X : Type) (H : CountModel X), CodeSat H (goals k) [] ↔
      Interp (DecodedModel c H) (p k) Empty.elim)
    (ok : ∀ b : LadderBook L, ∃ k, ∀ X D, Gamma b X D → ¬ Interp D (p k) Empty.elim) :
    ∃ s k, runCodes c (QueryReplies h) goals s = some k ∧ ∀ g, SameReplies h g s →
      runCodes c (QueryReplies g) goals s = some k ∧
      (∀ X D, Gamma g X D → ¬ Interp D (p k) Empty.elim) := by
  obtain ⟨b,sub⟩ := stable_envelope (printed_stability h)
  obtain ⟨k,ban⟩ := ok b
  have no : ¬ HasModel (OracleTheory (generatedRules c) (QueryReplies h) (goals k)) := by
    rw [generated_model]
    exact fun ⟨X,H,mem,t⟩ => ban _ _ (sub _ _ mem.1 mem) ((good k X H).mp t)
  obtain ⟨s,j,t⟩ := oracle_search (generatedRules c) (QueryReplies h) goals ⟨k,no⟩
  refine ⟨s,j,(t _ (fun _ _ => rfl)).1,?_⟩
  intro g agree
  obtain ⟨hit,bad⟩ := t (QueryReplies g) agree
  refine ⟨hit,?_⟩
  intro X D mem u
  obtain ⟨x⟩ := mem.1
  let H := NumberedModel c D x
  have e : DecodedModel c H = D := numbered_model c D x
  exact bad ((generated_model c g (goals j)).mpr ⟨X,H,by rw [e]; exact printed_contains mem,
    (good j X H).mpr (by rw [e]; exact u)⟩)

variable [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)] {w : ℕ} (a : Fits L w)

def counterCodes (j : ℕ) := FormulaCode.neg (generatedPrefix c a j)

theorem effective_cutoff (h : LadderBook L) :
    ∃ s k, runCodes c (QueryReplies h) (counterCodes c a) s = some k ∧ ∀ g,
      SameReplies h g s → runCodes c (QueryReplies g) (counterCodes c a) s = some k ∧
        ∀ X D, Gamma g X D → PassesAt (UniversalSchedule a) D k := by
  have ok (b : LadderBook L) := scheduled_description a b
  obtain ⟨s,k,t,r⟩ := code_replay c h (CounterexampleTo (UniversalSchedule a))
    (counterCodes c a) (fun i _ H => not_congr (wired_sentence c H
      (wireOK (wireSchedule a i).data)))
    (fun b => ⟨(ok b).choose,fun X D mem x => x ((ok b).choose_spec X D mem)⟩)
  exact ⟨s,k,t,fun g e => ⟨(r g e).1,fun X D m => not_not.mp ((r g e).2 X D m)⟩⟩

theorem effective_exclusion (h : LadderBook L) (G : SchemeData L) [d : SchemeWiring G] (r : ℕ) :
    ∃ s k, runCodes c (QueryReplies h) (generatedMinor c G r) s = some k ∧ ∀ g,
      SameReplies h g s → runCodes c (QueryReplies g) (generatedMinor c G r) s = some k ∧
        ∀ X D, Gamma g X D → Interp D (LocalOK G.desc) Empty.elim →
        ¬ CliqueMinor ((BuiltHost G.desc D).binary ()) r (k+2) := by
  have ban (b : LadderBook L) :
      ∃ k, ∀ X D, Gamma b X D → ¬ Interp D (MinorGoals G.desc r k) Empty.elim := by
    obtain ⟨n,t,b⟩ := exclusion_sentence G.desc b r
    exact ⟨n-2,by unfold MinorGoals; rw [Nat.sub_add_cancel t]; exact b⟩
  obtain ⟨s,k,b,t⟩ := code_replay c h (MinorGoals G.desc r) (generatedMinor c G r)
    (fun j _ H => wired_sentence c H (p := BadOrder G.desc r (j+2))
      (.conj (wireOK d.data) (wireMinor d.data r (j+2)))) ban
  refine ⟨s,k,b,fun g e => ⟨(t g e).1,?_⟩⟩
  intro X D m ok f
  have := m.1
  exact (t g e).2 X D m ⟨ok,(host_minor_test G.desc D r _).mpr f⟩

end SparseFO
