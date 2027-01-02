module
public import SparseFO.EntryRules

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {Ω : Type 1} {X : Ω → Type} {I A U B : Type} {L T : ℕ → Type}
  [DecidableEq I] [Finite A] [Finite I] (F : Description L I A U B)
  {D : ∀ o, StructureOn L (X o)} {E : ∀ o, StructureOn T (QNode F.book (D o))}

theorem book_rules (names : NamesBook F.book D E)
    (ok : ∀ o, Interp (D o) (SortCheck F) Empty.elim) :
    ∃ rules : I → SortRule T, ∀ o y, ∃ i, ByRule (E o) (addressMap F.book D o) (rules i) y := by
  have aux (n : ℕ) (i : I) (lt : F.level i < n) : ∃ a, TagRule F.book D E i a := by
    induction n generalizing i with
    | zero => omega
    | succ n ih =>
      exact entry_rule names (F.step i) (fun o => (ok o).2 i) (fun j h => ih j (by omega))
  choose rules tag using fun i => aux _ i (Nat.lt_succ_self _)
  exact ⟨rules,fun o y => ⟨y.1,tag _ o y rfl⟩⟩

variable [∀ n, Countable (L n)] {K : Structures L}

theorem family_growth (low : SingletonBounds K) [∀ o, Nontrivial (X o)]
    [∀ o, Finite (X o)] (x : ∀ o, X o) (mem : ∀ o, K _ (D o))
    (ok : ∀ o, Interp (D o) (SortCheck F) Empty.elim) {ε : ℝ} (eps : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ o, (Nat.card (QNode F.book (D o)) : ℝ) ≤
      C * (1 + Nat.card (X o) : ℝ)^(1+ε) := by
  let _ : Encodable (Σ n, ColorLang L Unit n) := Encodable.ofCountable _
  let _ : Encodable (Address I A) := Encodable.ofCountable _
  have data := book_projection F.book D x
  let H := fullQuotient (pointedBase D x) (addressMap F.book D)
  have names : NamesBook F.book D H := fun p =>
    pull_names data.down (address_pulls F.book D x p)
  obtain ⟨p,pres⟩ := full_presents data
  obtain ⟨rules,cover⟩ := book_rules F names ok
  obtain ⟨C,nn,b⟩ := projection_growth p (input_colors low) rules eps
  refine ⟨C,nn,?_⟩
  intro o
  let _ : Finite (QNode F.book (D o)) := Finite.of_surjective _ (data.down o)
  exact b _ _ _ _ _ _ ⟨D o,_,mem o,rfl⟩ (pres o) (cover o)

structure RichSample (K : Structures L) where
  carrier : Type
  fin : Finite carrier
  rich : Nontrivial carrier
  anchor : carrier
  facts : StructureOn L carrier
  mem : K carrier facts
  ok : Interp facts (SortCheck F) Empty.elim

theorem book_growth (low : SingletonBounds K) {ε : ℝ} (eps : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : Type) [Finite W] [Nontrivial W] (M : StructureOn L W),
      K W M → Interp M (SortCheck F) Empty.elim →
      (Nat.card (QNode F.book M) : ℝ) ≤ C * (1 + Nat.card W : ℝ)^(1+ε) := by
  let _ : ∀ o : RichSample F K, Finite o.carrier := RichSample.fin
  let _ : ∀ o : RichSample F K, Nontrivial o.carrier := RichSample.rich
  obtain ⟨C,nn,b⟩ := family_growth F (X := fun o : RichSample F K => o.carrier)
    (D := fun o => o.facts) low RichSample.anchor RichSample.mem RichSample.ok eps
  refine ⟨C,nn,?_⟩
  intro W fin rich M m ok
  exact b ⟨W,fin,rich,Classical.arbitrary W,M,m,ok⟩

end
end SparseFO
