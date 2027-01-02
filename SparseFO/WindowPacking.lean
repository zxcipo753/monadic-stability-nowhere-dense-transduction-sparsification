module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import SparseFO.Logic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Lattice.Union
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Ring

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {t n b : ℕ}
abbrev Windows (n t : ℕ) := Fin t → Fin n × Fin n

def Spaced (u : Windows n t) :=
  (∀ i, (u i).1.val ≤ (u i).2.val) ∧
    ∀ i j, i < j → (u i).2.val < (u j).1.val

def Pierces (n : ℕ) (Q : ℕ → ℕ → Prop) (s : Finset ℕ) :=
  ∀ x y, x ≤ y → y < n → Q x y → ∃ z ∈ s, x ≤ z ∧ z ≤ y

theorem window_alternative (Q : ℕ → ℕ → Prop) (t n a : ℕ) :
    (∃ u : Windows n t, Spaced u ∧ ∀ i, a ≤ (u i).1.val ∧ Q (u i).1.val (u i).2.val) ∨
    ∃ s : Finset ℕ, s.card ≤ t ∧ Pierces n (fun x y => a ≤ x ∧ Q x y) s := by
  induction t generalizing a with
  | zero =>
    exact .inl ⟨Fin.elim0,⟨fun i => i.elim0,fun i => i.elim0⟩,fun i => i.elim0⟩
  | succ t ih =>
    by_cases h : ∃ y, y < n ∧ ∃ x, a ≤ x ∧ x ≤ y ∧ Q x y
    · let y := Nat.find h
      obtain ⟨hy,x,ax,xy,q⟩ := Nat.find_spec h
      change y < n at hy
      change x ≤ y at xy
      rcases ih (y+1) with ⟨u,g,m⟩|⟨s,c,p⟩
      · let v : Windows n (t+1) := Fin.cons (⟨x,xy.trans_lt hy⟩,⟨y,hy⟩) u
        refine .inl ⟨v,⟨?_,?_⟩,?_⟩
        · intro i; cases i using Fin.cases with
          | zero => exact xy
          | succ i => exact g.1 i
        · intro i j e
          cases j using Fin.cases with
          | zero => exact (Fin.not_lt_zero _ e).elim
          | succ j =>
            cases i using Fin.cases with
            | zero => exact (m j).1
            | succ i => exact g.2 i j (Fin.succ_lt_succ_iff.mp e)
        intro i; cases i using Fin.cases with
        | zero => exact ⟨ax,q⟩
        | succ i => exact ⟨by have := (m i).1; change a ≤ (u i).1.val; omega,(m i).2⟩
      refine .inr ⟨insert y s,(card_insert_le _ _).trans (by omega),?_⟩
      rintro l r lr rn ⟨al,z⟩
      by_cases e : l ≤ y
      · exact ⟨y,mem_insert_self _ _,e,Nat.find_min' h ⟨rn,l,al,lr,z⟩⟩
      obtain ⟨w,m,d⟩ := p l r lr rn ⟨by omega,z⟩
      exact ⟨w,mem_insert_of_mem m,d⟩
    exact .inr ⟨∅,by simp,fun x y l r e => (h ⟨y,r,x,e.1,l,e.2⟩).elim⟩

theorem pierce_windows {Q : ℕ → ℕ → Prop}
    (h : ∀ u : Windows n t, Spaced u → (∀ i, Q (u i).1.val (u i).2.val) → False) :
    ∃ s : Finset ℕ, s.card ≤ t ∧ Pierces n Q s := by
  rcases window_alternative Q t n 0 with ⟨u,p,g⟩|⟨s,c,p⟩
  · exact (h u p (fun i => (g i).2)).elim
  exact ⟨s,c,fun x y a d q => p x y a d ⟨Nat.zero_le _,q⟩⟩

theorem union_budget {I J : Type} [DecidableEq J] {s : Finset I} {f : I → Finset J}
    {m : ℕ} (h : ∀ i, (f i).card ≤ m) :
    (s.biUnion f).card ≤ s.card * m := by
  apply le_trans card_biUnion_le
  simpa using sum_le_sum (s := s) (fun i _ => h i)

end
end SparseFO
