module
public import SparseFO.OracleStages

@[expose] public section
open Function
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} {X : Type}

abbrev QuestionList (L : ℕ → Type) := ℕ → LadderQuery L

def BoundRules (c : SymbolIndex L) (q : QuestionList L) : OracleRules :=
  fun j n => ClosedCode c (ForbidLadder (q j) (n+1))

def Replies (h : LadderBook L) (q : QuestionList L) : ℕ → ℕ := fun i => AnswerBound h (q i)

def ListsTheory (c : SymbolIndex L) (q : QuestionList L) (h : LadderBook L) :=
  ∀ a, ∃ j, BoundRules c q j (Replies h q j) = ClosedCode c (ForbidLadder a (AnswerBound h a + 1))

/-- This is countability only. Selection of a preimage is by choice. -/
theorem countable_queries (c : SymbolIndex L) (h : LadderBook L) :
    ∃ q, ListsTheory c q h := by
  classical
  let d : LadderQuery L := ⟨Empty,.eq (.inl 0) (.inl 0),Empty.elim⟩
  let f := fun a => Encodable.encode (ClosedCode c (ForbidLadder a (AnswerBound h a + 1)))
  let q : QuestionList L := fun i => if t : ∃ a, f a = i then t.choose else d
  refine ⟨q,?_⟩
  intro a
  refine ⟨f a,Encodable.encode_injective ?_⟩
  change f (q (f a)) = f a
  have t : ∃ b, f b = f a := ⟨a,rfl⟩
  dsimp [q]
  split
  next g => exact g.choose_spec
  next g => exact (g t).elim

theorem gamma_codes {c : SymbolIndex L} {q : QuestionList L} {h : LadderBook L}
    (full : ListsTheory c q h) (H : CountModel X) :
    (∀ j, CodeSat H (BoundRules c q j (Replies h q j)) []) ↔ Gamma h X (DecodedModel c H) := by
  constructor
  · intro all
    let _ : Nonempty X := ⟨H.point⟩
    apply queries_gamma
    intro a
    obtain ⟨i,e⟩ := full a
    exact (closed_code c H _).mp (e ▸ all i)
  exact fun mem i => (closed_code c H _).mpr (gamma_forbids mem (q i))

theorem code_theory {c : SymbolIndex L} {q : QuestionList L} {h : LadderBook L}
    (full : ListsTheory c q h) (p : Bare L Empty) :
    HasModel (OracleTheory (BoundRules c q) (Replies h q) (ClosedCode c p)) ↔
    ∃ X D, Gamma h X D ∧ Interp D p Empty.elim := by
  constructor
  · rintro ⟨X,H,g⟩
    exact ⟨X,DecodedModel c H,(gamma_codes full H).mp (fun j => g (j+1) _ rfl),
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
  exact (gamma_codes full H).mpr (by rw [e]; exact mem) i

def TheoryRun (c : SymbolIndex L) (q : QuestionList L) (h : LadderBook L)
    (p : ℕ → Bare L Empty) (s : ℕ) :=
  RecordedRun (BoundRules c q) (Replies h q) (ClosedCode c ∘ p) s

theorem theory_run {c : SymbolIndex L} {q : QuestionList L} {h : LadderBook L}
    (full : ListsTheory c q h) (p : ℕ → Bare L Empty)
    (ok : ∃ k, ∀ X D, Gamma h X D → ¬ Interp D (p k) Empty.elim) :
    ∃ s k, TheoryRun c q h p s = some k ∧
      ∀ g, (∀ i < StageLimit s, Replies h q i = Replies g q i) →
        TheoryRun c q g p s = some k ∧
        (ListsTheory c q g → ∀ X D, Gamma g X D → ¬ Interp D (p k) Empty.elim) := by
  obtain ⟨k,bad⟩ := ok
  have no : ¬ HasModel (OracleTheory (BoundRules c q) (Replies h q) (ClosedCode c (p k))) := by
    rw [code_theory full]
    exact fun ⟨_,_,mem,g⟩ => bad _ _ mem g
  obtain ⟨s,j,t⟩ := oracle_search (BoundRules c q) (Replies h q) (ClosedCode c ∘ p) ⟨k,no⟩
  refine ⟨s,j,(t _ (fun _ _ => rfl)).1,?_⟩
  intro g agree
  obtain ⟨hit,ban⟩ := t (Replies g q) agree
  exact ⟨hit,fun f X D mem a => ban ((code_theory f (p j)).mpr ⟨X,D,mem,a⟩)⟩

end
end SparseFO
