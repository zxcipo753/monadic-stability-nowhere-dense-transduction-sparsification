module
public import SparseFO.GuardClock
public import SparseFO.GuardBudget

@[expose] public section
open Function Finset
namespace SparseFO


variable {L : ℕ → Type} [Finite (PositiveSymbols L)] {P : Type} {m : ℕ} (Q : ℕ → GraphQuestion P 0) (f : P ≃ Fin m) (work : ℕ → ℕ) (A : ℕ → SchemeData L)
variable {K : ∀ X : Type, (X → X → Prop) → Prop} (nd : NowhereDense K)
  {ε : ℝ} (pos : 0 < ε)

/- The cost comparison uses k only after the winning test has been
identified. No state transition reads k. -/
include nd pos in
theorem guard_pass (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → Simple E →
      ∀ g, ShowsGraph g E → ∀ b (u : GuardOrder Q n g)
      (Z : Type) (D : StructureOn L Z) (i : ℕ), i ≤ k → FirstPass A D i →
      (∀ j, Sat (assignment E b) (Q j) Fin.elim0 ↔
        PassesAt A D j) →
      let q := guardReply Q f work n g b u
      (∀ j ≤ i, GuardEvidence Q f n g b u j) ∧
      ∃ t, GuardRun q 0 t i ∧ ReachesOutput (guardNext q) 0 (i+1) i ∧
        (t:ℝ) ≤ C*((n:ℝ)+1)^(2+ε) := by
  choose C h t using fun j => guard_clock Q f work j nd pos
  refine ⟨∑ j ∈ Icc 0 k, C j,sum_nonneg (fun j _ => h j),?_⟩
  intro n E mem s g showG b u Z D i ik first sat q
  have r (j) := t j n E mem s g showG b u
  have yes (j) : (q j).1 = true ↔ PassesAt A D j := (r j).2.1.trans (sat j)
  refine ⟨fun j _ => (r j).1,guard_budget (C := C) (q := q) ((yes i).mpr first.1) ?_ ik (fun j _ => (r j).2.2)⟩
  exact fun j lt => Bool.eq_false_iff.mpr fun w => (not_lt_of_ge (first.2 j ((yes j).mp w))) lt

end SparseFO
