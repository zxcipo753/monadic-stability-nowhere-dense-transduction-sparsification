module
public import SparseFO.OrderGuarantee

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {K : ∀ X : Type, (X → X → Prop) → Prop}

theorem graph_order (nd : NowhereDense K) (r : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (X : Type) [Fintype X] (G : X → X → Prop), SubgraphFamily K X G →
      Simple G → ∀ (P : X → X → Bool), BitRelation P = ClosedBall G r →
      ∀ (balls l : List X), balls.Nodup → balls.toFinset = univ → l.Nodup →
      ∀ eq : DecidableEq X, let v := @BallOrder X eq P balls l
        v.Perm l ∧ ∀ z, ((MakeIndex P v z false).length : ℝ) ≤
          D * ((Fintype.card X : ℝ)+1)^ε := by
  obtain ⟨D,p,g⟩ := low_crossing nd r pos
  refine ⟨D,p,?_⟩
  intro X _ G m s P h balls l a b d eq
  have same : eq = (fun x y : X => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  subst eq
  have f : GreedyList (BitRelation P) l.toFinset (fun _ => 1) (BallOrder P balls l) :=
    halves_greedy P a b d (BinaryLength l.length)
  refine ⟨greedy_perm P d rfl f,?_⟩
  intro z
  have u := g X G m s _ _ (h ▸ f) z
  rw [← h] at u
  have t : (fun y => !(false == P y z)) = (fun y => P y z) := by
    funext y; cases P y z <;> rfl
  dsimp only [MakeIndex]
  rw [t,plan_length]
  simpa only [Bool.false_eq_true,BitRelation] using u

end
end SparseFO
