module
public import SparseFO.CertifiedColumns

@[expose] public section
open Function Finset
namespace SparseFO
abbrev LocalEngine (Q l h : ℕ) :=
  ∀ (P : Type) (i : ℕ) (F : GTest P),
    TestScript (CertifiedColumn Q l h true) Q {i} F → LocalAt Q {i} F →
      CertifiedColumn Q l h true (fun G x => Full F G (fun _ => x))

variable {P : Type} {Q l h q i : ℕ} {u : Bool} {F : GTest P} {M : Ink P}
    (solve : LocalEngine Q l h)

def guardColumn (i : ℕ) {F : GTest P}
    (r : CertifiedColumn Q l h true (fun G x => Full F G (fun _ => x))) :
    CertifiedColumn Q l h true (UnarySet i F) where
  program := r.program
  bound := by
    obtain ⟨c,w⟩ := r.bound
    refine ⟨c,fun b => ?_⟩
    obtain ⟨v,z⟩ := w b
    exact ⟨⟨v.1,fun a A t x m => (v.2 a A t x m).trans (and_iff_right (m rfl)).symm⟩,z⟩

def compileStep {C : Ink P → Type 1} (read : ∀ A, C A → CertifiedColumn Q l h true A)
    (small : q ≤ Q) :
    {M : Ink P} → ColumnStep q C M → CertifiedColumn Q l h true M
  | _,.carry b => read _ b
  | _,.test i t a =>
    guardColumn i (solve _ i _ (widenScript read t small) (local_raise a small))
  | _,.inter x y =>
    compilePair (compileStep read small x) (compileStep read small y) false
  | _,.diff x y =>
    compilePair (compileStep read small x) (compileStep read small y) true
  | _,.around d x => compileBall (compileStep read small x) d

def compileColumns : (q : ℕ) → q ≤ Q → (M : Ink P) →
    ColumnScript P q M → CertifiedColumn Q l h true M
  | 0,_,_,b => compileSource b
  | q+1,e,_,b =>
    let le := Nat.le_of_succ_le e
    compileStep solve (compileColumns q le) le b

def compileLeaf (t : TypedLeaf P Q (AtSlot u i)) :
    CertifiedColumn Q l h u (fun G x => Full t.body G (fun _ => x)) := by
  rcases t with ⟨V,sub,F,b⟩
  cases b with
  | bit a => exact compileAny (compileColumns solve Q le_rfl _ a) u
  | test n p a =>
    cases u with
    | false => simp [AtSlot] at sub; exact (n.ne_empty sub).elim
    | true =>
      have e : V = {i} := by
        obtain ⟨j,hj⟩ := n
        have v : j = i := mem_singleton.mp (sub hj)
        exact Subset.antisymm sub (singleton_subset_iff.mpr (v ▸ hj))
      rw [e] at p a
      exact solve P i _ (widenScript (compileColumns solve Q le_rfl) p le_rfl) a

def compileLocal (t : LocalScript Q (AtSlot u i) (Full F)) :
    CertifiedColumn Q l h u (fun G x => Full F G (fun _ => x)) := by
  letI := t.finite
  letI := t.comparison
  refine compileJoin (fun j G x => Full (t.leaves j).body G (fun _ => x))
    (fun j => compileLeaf solve (t.leaves j)) t.table ?_
  intro A x m v e
  exact t.law A (fun _ => x) (by
    intro j hj; cases u <;> simp [AtSlot] at hj; exact m rfl) v e

def compileTest (t : TestScript ColorSource Q (AtSlot u i) F) :
    CertifiedColumn Q l h u (fun G x => Full F G (fun _ => x)) :=
  compileLocal solve (localizeScript t)

end SparseFO
