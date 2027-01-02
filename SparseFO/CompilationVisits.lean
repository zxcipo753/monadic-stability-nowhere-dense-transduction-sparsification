module
public import SparseFO.CompilerRows

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {n k : ℕ} {P : Type} {E : Fin n → Fin n → Prop}

def callWidth (p : GraphQuestion P k) (fee : ℕ → ℕ) (d : ℕ) :=
  let g := emitQuestion p
  20+fee d+recipeSize (g.2 d)+(d+1)*(3*Radius g.1+2)

/-- Scans of the history, then one full global scan per row position.
The cubic factor allows a complete search through a finite dictionary
for each bit of a vector key, including construction of that key. -/
def allocationSteps (p : GraphQuestion P k) (fee : ℕ → ℕ) (s : Simple E) :=
  let g := emitQuestion p
  let H := FreshRun E (3*Radius g.1) univ
  let d := rankDepth s H
  let b := callWidth p fee d
  b^3 * (graphPass s g.1 (b-2) H + (n+1)*(rowPositions s (g.2 d) H+1))

def markingSteps (p : GraphQuestion P k) (fee : ℕ → ℕ) (s : Simple E) (a : MarkInput n P) :=
  let g := emitQuestion p
  let b := callWidth p fee (graphDepth g.1 s)
  b^3 * (answerSteps (fromRecipes g.2 n E s) a+n+1)

theorem width_room (p : GraphQuestion P k) (fee : ℕ → ℕ) (d : ℕ) :
    20 ≤ callWidth p fee d := by unfold callWidth; dsimp only; omega

theorem reserve_power (b t u v w : ℕ) (pos : 20 ≤ b)
    (h : t ≤ (b-2+2)^2*u) :
    b^3*(t+v) ≤ b^6*(u+w+v) := by
  rw [Nat.sub_add_cancel (by omega : 2 ≤ b)] at h
  have z : 1 ≤ b^2 := Nat.one_le_pow _ _ (by omega)
  refine (Nat.mul_le_mul_left _ (Nat.add_le_add h (Nat.le_mul_of_pos_left v z))).trans ?_
  rw [← mul_add,← mul_assoc,← pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by decide))
    (Nat.add_le_add_right (Nat.le_add_right _ _) _)

theorem allocation_steps (p : GraphQuestion P k) (fee : ℕ → ℕ) (s : Simple E) :
    allocationSteps p fee s ≤ prepareCharge p fee s := by
  let Q := (emitQuestion p).1
  let H := FreshRun E (3*Radius Q) univ
  let b := callWidth p fee (rankDepth s H)
  let g := fromRecipes (emitQuestion p).2 n E s
  have y := graph_pass (rank_volume s H n (by simp)) (b-2)
  let u := rankMeter s H + (n+1)*rankVolume s (Radius Q) n H 0
  unfold allocationSteps
  dsimp only
  rw [row_positions,card_univ,Fintype.card_fin]
  have e := reserve_power b _ u ((n+1)*(arrayWork g n+1)) (buildVisits p g) (width_room _ _ _) y
  apply e.trans
  change b^6*_ ≤ b^6*(rankMeter s H + directories Q s + buildVisits p g +
    (n+1)*arrayWork g n + n + 1)
  apply Nat.mul_le_mul_left
  unfold u directories
  rw [mul_add (n+1),mul_one,mul_add (n+1),mul_one]
  dsimp only [H]
  omega

theorem marking_steps (p : GraphQuestion P k) (fee : ℕ → ℕ) (s : Simple E) (a : MarkInput n P) :
    markingSteps p fee s a ≤ replyCharge p fee s a := by
  let d := graphDepth (emitQuestion p).1 s
  apply Nat.mul_le_mul_right
  exact Nat.pow_le_pow_right (show 0 < callWidth p fee d by have := width_room p fee d; omega)
    (by decide : 3 ≤ 6)

end
end SparseFO
