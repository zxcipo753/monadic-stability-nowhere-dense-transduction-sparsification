module
public import SparseFO.FrozenQuantifiers
public import SparseFO.RecursiveSizes

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

def numberedMin (X : Type) (m : ℕ) (e : X = Fin m) (A : X → Prop) (h : ∃ x, A x) :
    {x // A x} := by
  subst X
  let S := univ.filter A
  have t : S.Nonempty := by obtain ⟨y,u⟩ := h; exact ⟨y,mem_filter.mpr ⟨mem_univ _,u⟩⟩
  exact ⟨S.min' t,(mem_filter.mp (S.min'_mem t)).2⟩

/-- In the algorithm the ambient carrier is always the original
numbered vertex set, also at children. There is a canonical increasing
scan on every such carrier. The second branch is only used to interpret
the logical identities on other types. -/
def numberedPick {X : Type} (A : X → Prop) (h : ∃ x, A x) : {x // A x} := by
  by_cases t : ∃ n, X = Fin n
  · have e : X = Fin (Nat.find t) := Nat.find_spec t
    exact numberedMin X _ e A h
  exact ⟨_,Classical.choose_spec h⟩

theorem numbered_pick {n : ℕ} (A : Fin n → Prop) (h : ∃ x, A x) :
    ∀ y, A y → (numberedPick A h).val ≤ y := by
  have t : ∃ m, Fin n = Fin m := ⟨n,rfl⟩
  unfold numberedPick
  rw [dite_eq_left t]
  revert A h
  suffices p : ∀ (m : ℕ) (eq : Fin n = Fin m), ∀ (A : Fin n → Prop) (h : ∃ x, A x),
      ∀ y, A y → (numberedMin (Fin n) m eq A h).val ≤ y from p _ _
  intro m eq
  have u := Fintype.card_congr (Equiv.cast eq)
  simp only [Fintype.card_fin] at u
  subst m
  intro A h y hy
  exact Finset.min'_le _ _ (mem_filter.mpr ⟨mem_univ _,hy⟩)

variable {P : Type} {q : ℕ}

def ScanOne (M : Ink P) : Ink P := fun G x =>
  if h : ∃ y, G.live y ∧ M G y then x = (numberedPick _ h).val else False

theorem scan_one {M : Ink P} {G : Canvas P} {x : G.X} (h : ScanOne M G x) :
    G.live x ∧ M G x := by
  unfold ScanOne at h
  split at h
  · rename_i e
    exact h.symm ▸ (numberedPick _ e).property
  exact h.elim

theorem scan_present {M : Ink P} {G : Canvas P} (h : ∃ y, G.live y ∧ M G y) :
    ∃ v, G.live v ∧ M G v ∧ ∀ y, ScanOne M G y ↔ y = v :=
  ⟨_,(numberedPick _ h).property.1,(numberedPick _ h).property.2,
    fun _ => by simp only [ScanOne,dite_eq_left h]⟩

def ScanAround (M : Ink P) (d : ℕ) : Ink P := fun G x =>
  ∃ y, G.live y ∧ ScanOne M G y ∧ Within G.E G.live y d x

/-- Each extra ball column has exactly one possible source. -/
inductive ScanSets (base : Ink P → Prop) : Ink P → Prop where
  | given {M} : base M → ScanSets base M
  | inter {M N} : ScanSets base M → ScanSets base N → ScanSets base (fun G x => M G x ∧ N G x)
  | diff {M N} : ScanSets base M → ScanSets base N → ScanSets base (fun G x => M G x ∧ ¬ N G x)
  | around {M} (d : ℕ) : ScanSets base M → ScanSets base (ScanAround M d)

def ScanInk (P : Type) : ℕ → Ink P → Prop
  | 0 => InputInk P
  | q+1 => ScanSets (fun A => ScanInk P q A ∨ ∃ (i : ℕ) (F : GTest P),
      Budget (ScanInk P q) q {i} F ∧ LocalAt q {i} F ∧ A = UnarySet i F)

theorem scan_next {A : Ink P} (h : ScanInk P q A) : ScanInk P (q+1) A := by
  rw [ScanInk]; exact .given (.inl h)

theorem scan_input {A : Ink P} (h : InputInk P A) : ScanInk P q A := by
  induction q with
  | zero => exact h
  | succ _ ih => exact scan_next ih

end
end SparseFO
