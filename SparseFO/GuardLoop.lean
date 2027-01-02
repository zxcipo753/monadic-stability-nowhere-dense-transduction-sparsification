module
public import SparseFO.FiniteExecution

@[expose] public section
open Function Finset
namespace SparseFO


def guardNext (q : ℕ → Bool × ℕ) (j : ℕ) : ℕ ⊕ ℕ :=
  if (q j).1 then .inl j else .inr (j+1)

/-- The successful test is charged once, as is each failed test.
There is no prefix length in the machine state. -/
inductive GuardRun (q : ℕ → Bool × ℕ) : ℕ → ℕ → ℕ → Prop where
  | stop {j} (e : (q j).1 = true) : GuardRun q j (j+2+(q j).2) j
  | skip {j u i} (e : (q j).1 = false) (r : GuardRun q (j+1) u i) :
      GuardRun q j (j+2+(q j).2+u) i

theorem guard_reaches {q : ℕ → Bool × ℕ} {i j t : ℕ} (h : GuardRun q j t i) :
    j ≤ i ∧ ReachesOutput (guardNext q) j (i+1-j) i ∧
    t = ∑ k ∈ Icc j i, (k+2+(q k).2) := by
  induction h with
  | @stop j e =>
    refine ⟨le_rfl,?_,by simp⟩
    rw [show j+1-j = 1 by omega]
    exact .last (by simp [guardNext,e])
  | @skip j u i e _ ih =>
    obtain ⟨l,r,v⟩ := ih
    refine ⟨by omega,?_,?_⟩
    · rw [show i+1-j = (i+1-(j+1))+1 by omega]
      exact .next (by simp [guardNext,e]) r
    have s : Icc j i = insert j (Icc (j+1) i) := by ext; simp; omega
    rw [s,sum_insert (by simp),v]

theorem guard_stop {q : ℕ → Bool × ℕ} {i : ℕ}
    (last : (q i).1 = true) (early : ∀ j < i, (q j).1 = false) (j : ℕ) (le : j ≤ i) :
    ∃ t, GuardRun q j t i := by
  induction le using Nat.decreasingInduction with
  | self => exact ⟨_,.stop last⟩
  | of_succ j l ih =>
    obtain ⟨t,r⟩ := ih
    exact ⟨_,.skip (early j l) r⟩

theorem guard_unique {q : ℕ → Bool × ℕ} {i j k t v : ℕ} (u : GuardRun q j t i)
    (w : GuardRun q j v k) : i = k ∧ t = v := by
  obtain ⟨_,r,e⟩ := guard_reaches u
  obtain ⟨_,s,d⟩ := guard_reaches w
  obtain ⟨_,rfl⟩ := output_unique r s
  exact ⟨rfl,e.trans d.symm⟩

end SparseFO
