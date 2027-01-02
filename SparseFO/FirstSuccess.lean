module
public import SparseFO.EffectiveSearch

@[expose] public section
open Function Finset
namespace SparseFO

/-- Unbounded sequential search. The termination proof is erased. -/
def firstSome (p : ℕ → Option ℕ) (h : ∃ s k, p s = some k) : ℕ :=
  Nat.find (p := fun s => (p s).isSome = true)
    (by obtain ⟨s,k,e⟩ := h; exact ⟨s,by simp [e]⟩)

theorem first_some (p : ℕ → Option ℕ) (h : ∃ s k, p s = some k) :
    ∃ k, p (firstSome p h) = some k ∧ ∀ j < firstSome p h, p j = none := by
  unfold firstSome
  have ex : ∃ s, (p s).isSome = true := by obtain ⟨s,k,e⟩ := h; exact ⟨s,by simp [e]⟩
  have u : (p (Nat.find ex)).isSome = true := Nat.find_spec ex
  refine ⟨_,(Option.some_get u).symm,?_⟩
  intro j lt
  exact Option.not_isSome_iff_eq_none.mp (Nat.find_min ex lt)

theorem first_some_replay (p q : ℕ → Option ℕ) (h : ∃ s k, p s = some k)
    (g : ∃ s k, q s = some k) (same : ∀ i ≤ firstSome p h, p i = q i) :
    firstSome p h = firstSome q g := by
  obtain ⟨a,u,t⟩ := first_some p h
  obtain ⟨b,v,w⟩ := first_some q g
  rcases lt_trichotomy (firstSome p h) (firstSome q g) with lt|e|gt
  · rw [same _ le_rfl,w _ lt] at u
    contradiction
  · exact e
  rw [← same _ gt.le,t _ gt] at v
  contradiction

variable {L : ℕ → Type} [Encodable (Σ n, L n)] [Fintype (PositiveSymbols L)]
    [Encodable (PositiveSymbols L)] (c : SymbolIndex L) {w : ℕ} (a : Fits L w)

def DirectBits {X : Type} [DecidableEq X] (H : FiniteTable X) (i : ℕ) :=
  (CheckCode H (generatedPrefix c a i) []).1

variable {X : Type} [DecidableEq X] (H : FiniteTable X)

theorem bits_exist : ∃ i, DirectBits c a H i = true := by
  obtain ⟨i,h,_⟩ := universal_halt c a H
  exact ⟨i,(generated_check c a H i).mpr h.1⟩

def DirectIndex := Nat.find (bits_exist c a H)

theorem direct_index :
    FirstPass (UniversalSchedule a) (SuppliedData c H) (DirectIndex c a H) ∧
    ∀ s > DirectIndex c a H, TableScan H (generatedPrefix c a) s = some (DirectIndex c a H) := by
  have h : FirstPass (UniversalSchedule a) (SuppliedData c H) (DirectIndex c a H) :=
    ⟨(generated_check c a H _).mp (Nat.find_spec (bits_exist c a H)),
     fun i t => Nat.find_min' _ ((generated_check c a H i).mpr t)⟩
  refine ⟨h,?_⟩
  obtain ⟨j,u,v⟩ := universal_halt c a H
  rw [first_pass_unique h u]
  intro s lt
  rw [generated_scan]
  exact v s lt

end SparseFO
