module
public import SparseFO.CompilerTheory
public import SparseFO.HostMinorTest
public import SparseFO.DirectSearch

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} {I A U B X : Type} {c : SymbolIndex L} {q : QuestionList L}
    {h : LadderBook L} [Finite (PositiveSymbols L)]

def CounterexampleTo (S : ℕ → SchemeData L) (k : ℕ) : Bare L Empty :=
  .neg (LocalOK (S k).desc)

theorem compile_prefix (full : ListsTheory c q h) (S : ℕ → SchemeData L)
    (available : ∃ k, ∀ X D, Gamma h X D → PassesAt S D k) :
    ∃ s k, TheoryRun c q h (CounterexampleTo S) s = some k ∧
      (∀ X D, Gamma h X D → PassesAt S D k) ∧
      (∀ X D, Gamma h X D → ∃ i : Fin (k+1), FirstPass S D i ∧
        CorrectGraph (IndexedHost S D i) (SharedReader S k) D (LocalPoint (S i).desc D)) ∧
      ∀ g, (∀ i < StageLimit s, Replies h q i = Replies g q i) →
        TheoryRun c q g (CounterexampleTo S) s = some k ∧
        (ListsTheory c q g → ∀ X D, Gamma g X D → PassesAt S D k) := by
  obtain ⟨k,u⟩ := available
  obtain ⟨s,j,hit,t⟩ := theory_run full (CounterexampleTo S)
    ⟨k,fun X D mem e => e (u X D mem)⟩
  have yes : ∀ X D, Gamma h X D → PassesAt S D j :=
    fun X D mem => not_not.mp ((t h (fun _ _ => rfl)).2 full X D mem)
  refine ⟨s,j,hit,yes,fun _ _ mem => search_prefix S h yes mem,?_⟩
  exact fun g agree => ⟨(t g agree).1,fun f X D m => not_not.mp ((t g agree).2 f X D m)⟩

variable [DecidableEq I] [Finite I] [Finite A] [Finite U] [Finite B] [DecidableEq B]
    (F : Description L I A U B)

def MinorGoals (r k : ℕ) := BadOrder F r (k+2)

theorem compile_exclusion (full : ListsTheory c q h) (r : ℕ) :
    ∃ s k, TheoryRun c q h (MinorGoals F r) s = some k ∧
      (∀ X D, Gamma h X D → Interp D (LocalOK F) Empty.elim →
        ¬ CliqueMinor ((BuiltHost F D).binary ()) r (k+2)) ∧
      ∀ g, (∀ i < StageLimit s, Replies h q i = Replies g q i) →
        TheoryRun c q g (MinorGoals F r) s = some k ∧
        (ListsTheory c q g → ∀ X D, Gamma g X D → Interp D (LocalOK F) Empty.elim →
          ¬ CliqueMinor ((BuiltHost F D).binary ()) r (k+2)) := by
  obtain ⟨n,le,ban⟩ := exclusion_sentence F h r
  obtain ⟨s,k,hit,t⟩ := theory_run full (MinorGoals F r)
    ⟨n-2,by unfold MinorGoals; rw [Nat.sub_add_cancel le]; exact ban⟩
  have good (g : LadderBook L) (agree : ∀ i < StageLimit s, Replies h q i = Replies g q i)
      (f : ListsTheory c q g) (X : Type) (D : StructureOn L X)
      (mem : Gamma g X D) (ok : Interp D (LocalOK F) Empty.elim)
      (m : CliqueMinor ((BuiltHost F D).binary ()) r (k+2)) : False := by
    let _ := mem.1
    exact (t g agree).2 f X D mem ⟨ok,(host_minor_test F D r _).mpr m⟩
  exact ⟨s,k,hit,good h (fun _ _ => rfl) full,fun g e => ⟨(t g e).1,good g e⟩⟩

noncomputable def SchemeMinorGoals (S : SchemeData L) (r : ℕ) : ℕ → Bare L Empty := by
  classical
  exact MinorGoals S.desc r

theorem compile_prefix_exclusions (S : ℕ → SchemeData L) (full : ListsTheory c q h) (r m : ℕ) :
    ∃ stages orders : Fin (m+1) → ℕ,
      (∀ j : Fin (m+1), TheoryRun c q h (SchemeMinorGoals (S j) r) (stages j) = some (orders j)) ∧
      ∀ g, (∀ i < univ.sup (fun j => StageLimit (stages j)), Replies h q i = Replies g q i) →
        (∀ j : Fin (m+1), TheoryRun c q g (SchemeMinorGoals (S j) r) (stages j) = some (orders j)) ∧
        (ListsTheory c q g → ∀ X D, Gamma g X D → ∀ j : Fin (m+1), PassesAt S D j →
          ¬ CliqueMinor ((IndexedHost S D j).binary ()) r (univ.sup orders + 2)) := by
  classical
  choose s k hit _ t using fun j : Fin (m+1) => compile_exclusion (S j).desc full r
  refine ⟨s,k,hit,?_⟩
  intro g agree
  have bound (j : Fin (m+1)) := t j g (fun i lt => agree i (lt_of_lt_of_le lt
    (le_sup (f := fun j => StageLimit (s j)) (mem_univ j))))
  exact ⟨fun j => (bound j).1,fun f X D mem j ok bad =>
    (bound j).2 f X D mem ok (minor_order (Nat.add_le_add_right (le_sup (mem_univ j)) 2) bad)⟩

end SparseFO
