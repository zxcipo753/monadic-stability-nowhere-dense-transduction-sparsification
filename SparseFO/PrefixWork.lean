module
public import SparseFO.FormulaMachine
public import SparseFO.TotalReader

@[expose] public section
open Function
namespace SparseFO
variable {X : Type} [DecidableEq X]

/-- Full tabulation through a fixed cutoff. Each entry also charges one
unit for the Boolean scan. -/
def PrefixWork (H : FiniteTable X) (p : ℕ → FormulaCode) : ℕ → ℕ
  | 0 => 0
  | k+1 => PrefixWork H p k + (CheckCode H (p k) []).2 + 1

def PrefixWeight (p : ℕ → FormulaCode) : ℕ → ℕ
  | 0 => 0
  | k+1 => PrefixWeight p k + FormWeight (p k) + 1

def PrefixDepth (p : ℕ → FormulaCode) : ℕ → ℕ
  | 0 => 0
  | k+1 => max (PrefixDepth p k) (QuantDepth (p k))

theorem prefix_cost (H : FiniteTable X) (p : ℕ → FormulaCode) (s : ℕ) :
    PrefixWork H p s ≤ PrefixWeight p s * (H.data.length+1)^PrefixDepth p s := by
  induction s with
  | zero => simp [PrefixWork,PrefixWeight]
  | succ k ih =>
    rw [PrefixWork,PrefixWeight,PrefixDepth,Nat.succ_mul,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add
      (ih.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))))
      ((check_cost H (p k) []).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))))
      (Nat.one_le_pow _ _ (Nat.succ_pos _))

variable {L : ℕ → Type} {c : SymbolIndex L} {q : QuestionList L}
    {h : LadderBook L} [Finite (PositiveSymbols L)]

theorem compiled_cost (full : ListsTheory c q h) (S : ℕ → SchemeData L)
    (available : ∃ k, ∀ X D, Gamma h X D → PassesAt S D k) :
    ∃ s k, TheoryRun c q h (CounterexampleTo S) s = some k ∧
      ∀ (X : Type) [DecidableEq X] (H : FiniteTable X),
      Gamma h X (DecodedModel c (TableModel H)) →
      (∃ i ≤ k, TableScan H (SearchCode c S) (k+1) = some i ∧
        FirstPass S (DecodedModel c (TableModel H)) i) ∧
      PrefixWork H (SearchCode c S) (k+1) ≤ PrefixWeight (SearchCode c S) (k+1) *
        (H.data.length+1)^PrefixDepth (SearchCode c S) (k+1) := by
  obtain ⟨s,k,hit,u,_⟩ := compile_prefix full S available
  refine ⟨s,k,hit,?_⟩
  intro X _ H m
  refine ⟨?_,prefix_cost _ _ _⟩
  have test (i) : (CheckCode H (SearchCode c S i) []).1 = true ↔
      PassesAt S (DecodedModel c (TableModel H)) i :=
    (check_code H _ _).trans (closed_code _ _ _)
  rcases scan_index test (k+1) with ⟨_,bad⟩|⟨i,l,e,a⟩
  · exact (bad k (Nat.lt_succ_self _) (u _ _ m)).elim
  exact ⟨i,Nat.le_of_lt_succ l,e,a⟩

end SparseFO
