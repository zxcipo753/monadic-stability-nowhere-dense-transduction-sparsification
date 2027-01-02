module
public import SparseFO.SyntaxLoop

@[expose] public section
open Function Finset
namespace SparseFO


variable {P : Type} {M N : Ink P → Type 1} {q Q i j l h : ℕ}
    {U : Finset ℕ} {F : GTest P} {u : Bool}

def widenJob (s : ∀ i, M i → N i) (work : ∀ i a, FormJob (s i a)) :
    {q j : ℕ} → {U : Finset ℕ} → {F : GTest P} →
    (t : TestScript M q U F) → (le : q ≤ j) → FormJob (widenScript s t le)
  | _,_,_,_,.eq,_ => .record _
  | _,_,_,_,.adj,_ => .record _
  | _,_,_,_,.dist _,_ => .record _
  | _,_,_,_,.mark m,_ => (work _ m).map TestScript.mark
  | _,_,_,_,.neg t,a => (widenJob s work t a).map TestScript.neg
  | _,_,_,_,@TestScript.all _ _ _ _ I fi de g t,a =>
    (FormJob.table (v := fun i => widenScript s (t i) a)
      (fun i => widenJob s work (t i) a)).map (@TestScript.all _ _ _ _ I fi de g)
  | _,j,_,_,.ex e t,a => by
    cases j with
    | zero => omega
    | succ j => exact (widenJob s work t (Nat.le_of_succ_le_succ a)).map (TestScript.ex e)
  | _,_,_,_,.enlarge e t,a => (widenJob s work t a).map (TestScript.enlarge e)

def LocalJobs (s : LocalEngine Q l h) :=
  ∀ (P : Type) (i : ℕ) (F : GTest P)
    (t : TestScript (CertifiedColumn Q l h true) Q {i} F) (e : LocalAt Q {i} F),
    FormJob (s P i F t e)


def columnJob (s : LocalEngine Q l h) (engine : LocalJobs s) {M : Ink P → Type 1} (read : ∀ A, M A → CertifiedColumn Q l h true A)
    (work : ∀ A a, FormJob (read A a)) (small : q ≤ Q) :
    {A : Ink P} → (t : ColumnStep q M A) → FormJob (compileStep s read small t)
  | _,.carry a => work _ a
  | _,.test i t a =>
    let h := local_raise a small
    (FormJob.call (fun y => s _ i _ y h) (widenJob read work t small)
      (fun y => engine _ i _ y h)).map (guardColumn i)
  | _,.inter x y =>
    (columnJob s engine read work small x).pair (columnJob s engine read work small y) (fun a b => compilePair a b false)
  | _,.diff x y =>
    (columnJob s engine read work small x).pair (columnJob s engine read work small y) (fun a b => compilePair a b true)
  | _,.around d x => (columnJob s engine read work small x).map (fun a => compileBall a d)

def columnsJob (s : LocalEngine Q l h) (engine : LocalJobs s) : (q : ℕ) → (e : q ≤ Q) → (A : Ink P) → (t : ColumnScript P q A) →
    FormJob (compileColumns s q e A t)
  | 0,_,_,_ => .record _
  | q+1,e,_,t => columnJob s engine _ (columnsJob s engine q (Nat.le_of_succ_le e)) (Nat.le_of_succ_le e) t

def leafJob (s : LocalEngine Q l h) (engine : LocalJobs s) (t : TypedLeaf P Q (AtSlot u i)) : FormJob (compileLeaf s t) := by
  rcases t with ⟨V,sub,F,b⟩
  cases b with
  | bit a => exact (columnsJob s engine Q le_rfl _ a).map (fun b => compileAny b u)
  | test n p a =>
    cases u with
    | false => simp [AtSlot] at sub; exact (n.ne_empty sub).elim
    | true =>
      have e : V = {i} := by
        obtain ⟨j,hj⟩ := n
        have v : j = i := mem_singleton.mp (sub hj)
        exact Subset.antisymm sub (singleton_subset_iff.mpr (v ▸ hj))
      subst V
      exact FormJob.call (fun y => s P i _ y a)
        (widenJob _ (columnsJob s engine Q le_rfl) p le_rfl)
        (fun y => engine P i _ y a)

end SparseFO
