module
public import SparseFO.CrossingBound

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

def ClosedBall {X : Type} (G : X → X → Prop) (r : ℕ) (z : X) :=
  Within G (fun _ => True) z r

theorem ball_slope {X : Type} [Fintype X] {R : X → X → Prop} {C δ : ℝ} (nn : 0 ≤ C)
    (pos : 0 < δ) (trace : ∀ A U : Finset X, A.Nonempty →
      ((U.image (TraceAt R A)).card : ℝ) ≤ C * (1 + A.card : ℝ)^(1+δ)) :
    TraceSlope R (⌈C*((Fintype.card X : ℝ)+1)^δ⌉₊+1) := by
  intro A U
  rcases A.eq_empty_or_nonempty with h|h
  · subst A
    have b : U.image (TraceAt R ∅) ⊆ {∅} := by
      intro v m
      obtain ⟨x,_,rfl⟩ := mem_image.mp m
      simp [TraceAt]
    exact (card_le_card b).trans (by simp)
  let c := ⌈C*((Fintype.card X : ℝ)+1)^δ⌉₊
  have q : C * (1 + A.card : ℝ)^δ ≤ (c : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ pos.le) nn)
      (Nat.le_ceil _)
    rw [add_comm]
    exact add_le_add_left (by exact_mod_cast card_le_univ A) _
  have a := trace A U h
  rw [Real.rpow_add (by positivity),Real.rpow_one,mul_comm (1 + (A.card : ℝ)),← mul_assoc] at a
  have b := a.trans (mul_le_mul_of_nonneg_right q (by positivity))
  rw [add_comm (1 : ℝ)] at b
  exact le_trans (show (U.image (TraceAt R A)).card ≤ c*(A.card+1) by exact_mod_cast b)
    (Nat.mul_le_mul_right _ (Nat.le_succ _))

/-- Every tie breaking and every active subset work with the very same
original family of balls, even those centered at inactive vertices. -/
theorem low_crossing {K : ∀ X : Type, (X → X → Prop) → Prop} (nd : NowhereDense K)
    (r : ℕ) {ε : ℝ} (eps : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (X : Type) [Fintype X] (G : X → X → Prop), SubgraphFamily K X G →
      Simple G → ∀ (U : Finset X) (l : List X), GreedyList (ClosedBall G r) U (fun _ => 1) l →
        ∀ z, (Starts (fun x => ClosedBall G r x z) False l : ℝ) ≤
          D * ((Fintype.card X : ℝ)+1)^ε := by
  let δ := ε/3
  have p : 0 < δ := by unfold δ; positivity
  obtain ⟨C,nn,h⟩ := ball_traces nd r p
  refine ⟨14 * (C+2) * (1/(δ*Real.log 2)+1)^2,by positivity,?_⟩
  intro X _ G m s U l g z
  have t := greedy_runs (ball_slope nn p (h X G m s)) (Nat.succ_pos _) g z
  have a := run_bound p nn (Fintype.card X)
  rw [show δ+δ+δ = ε by unfold δ; ring] at a
  exact le_trans (Nat.cast_le.mpr t) a

end
end SparseFO
