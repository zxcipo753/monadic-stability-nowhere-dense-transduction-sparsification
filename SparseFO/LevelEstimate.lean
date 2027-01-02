module
public import SparseFO.CallVolume

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

theorem level_algebra {a D b P : ℝ} (n : 0 ≤ a) (m : 0 ≤ b) (u : 1 ≤ P) (v : 0 ≤ D) :
    a*b + a*D*(b+b*P) ≤ a*b*((1+2*D)*P) := by
  have h := mul_nonneg (mul_nonneg (mul_nonneg n m) (show 0 ≤ 1+D by linarith))
    (sub_nonneg.mpr u)
  linarith

variable {X : Type} [Fintype X] {G : X → X → Prop} {r n : ℕ} {S : Finset X}
  {D : ℝ} {W : ℕ → ℕ} {s : Simple G} {H : PrefixRun G (3*r) n S}

theorem level_power (S : Finset X) (p : ℕ) :
    (S.card : ℝ)^(p+1) ≤ S.card*(Fintype.card X : ℝ)^p := by
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast card_le_univ S) p) (by positivity)

theorem level_sum (bound : VolumeSlope G r D) (nn : 0 ≤ D)
    (A : Layout G r S) (V : BlockId A → ℕ → ℕ) {P : ℝ} (big : 1 ≤ P) (p : ℕ)
    (sub : ∀ i, (V i p : ℝ) ≤ (ClusterPiece A i).card*(Fintype.card X : ℝ)^p * P) :
    (LevelVolume A V p : ℝ) ≤ S.card*(Fintype.card X : ℝ)^p*((1+2*D)*P) := by
  let b := (Fintype.card X : ℝ)^p
  have h : 0 ≤ b := by unfold b; positivity
  have m : 0 ≤ P := by linarith
  unfold LevelVolume
  push_cast
  apply le_trans _ (level_algebra (a := S.card) (by positivity) h big nn)
  apply add_le_add (level_power S p)
  apply le_trans _ (mul_le_mul_of_nonneg_right (bound S A) (show 0 ≤ b+b*P by positivity))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_add,← mul_assoc]
  exact add_le_add (level_power _ p) (sub i)

theorem volume_depth (bound : VolumeSlope G r D) (nn : 0 ≤ D)
    {h : ℕ} (limit : ∀ j, DeletionRun G (3*r) j → j < h)
    (tree : VolumeTree s r H W) (p : ℕ) :
    (W p : ℝ) ≤ S.card*(Fintype.card X : ℝ)^p*(1+2*D)^(h-n) := by
  induction tree with
  | empty => simp
  | @fork n S H m A paths V _ ih =>
    have e : h-n = (h-(n+1))+1 := by have := limit _ H.past; omega
    rw [e,pow_succ']
    refine level_sum bound nn A V (one_le_pow₀ (by linarith)) p ?_
    intro i
    apply (ih i).trans
    have a := (next_size (paths i)).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr a)
      (by positivity)) (by positivity)

end
end SparseFO
