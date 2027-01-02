module
public import SparseFO.GraphMatrices
public import SparseFO.CachedEvaluation

@[expose] public section
open Function Finset
namespace SparseFO
noncomputable section
variable {n k m : ℕ} {P : Type} {E : Fin n → Fin n → Prop}

def requestedRadius (p : GraphQuestion P k) (s : Simple E) :=
  let Q := (emitQuestion p).1
  callWidth p (fun _ => 0) (rankDepth s (FreshRun E (3*Radius Q) univ)) - 2

def requestedSets (p : GraphQuestion P k) (s : Simple E) :=
  let Q := (emitQuestion p).1
  visitMasks s Q n (FreshRun E (3*Radius Q) univ)

def requestSteps (p : GraphQuestion P k) (s : Simple E) (g : BitStore) :=
  siteSteps n g (siteCode (requestedRadius p s)) ((requestedSets p s).map maskWord)

def requestTime (p : GraphQuestion P k) (s : Simple E) (g : BitStore) :=
  let z := requestSteps p s g
  32*z*BinaryLength (5*z+n+1)

theorem request_steps (p : GraphQuestion P k) (s : Simple E) {g : BitStore} (e : ShowsGraph g E) :
    requestSteps p s g ≤ 16*(materialize p (fun _ => 0) s * cellWidth p (fun _ => 0) s) := by
  let Q := (emitQuestion p).1
  let H := FreshRun E (3*Radius Q) univ
  apply (visited_sites e s (requestedRadius p s) n H).trans
  apply Nat.mul_le_mul_left
  apply le_trans _ (Nat.le_mul_of_pos_right _ (by unfold cellWidth BinaryLength; omega))
  simp only [materialize,requestedRadius,Q,H]
  omega

variable {K : ∀ X : Type, (X → X → Prop) → Prop}

theorem matrix_time (p : GraphQuestion P k) (small : k ≤ 1)
    (nd : NowhereDense K) {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → ∀ s : Simple E,
      ∀ z : ℕ, z ≤ 16*(materialize p (fun _ => 0) s * cellWidth p (fun _ => 0) s) →
        ((32*z*BinaryLength (5*z+n+1):ℕ):ℝ) ≤ C*((n:ℝ)+1)^(2+ε) := by
  obtain ⟨A,a,t⟩ := (cached_evaluation p small).2 (fun _ => 0) K nd _ (half_pos pos)
  obtain ⟨B,b,w⟩ := directory_width_bound (half_pos pos) (by positivity : (0:ℝ) ≤ 16*A)
  refine ⟨32*(16*A*B),by positivity,?_⟩
  intro n E m s z e
  have j := Nat.cast_le (α := ℝ) |>.mpr e
  rw [Nat.cast_mul,Nat.cast_ofNat] at j
  have u := j.trans (mul_le_mul_of_nonneg_left (t _ _ m s).1 (by positivity))
  rw [← mul_assoc] at u
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,mul_assoc, mul_assoc 32]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (mul_le_mul u (w _ _ u) (by positivity) (by positivity)).trans
  rw [mul_mul_mul_comm,← Real.rpow_add (by positivity),show (2:ℝ)+ε/2+ε/2 = 2+ε by ring]

theorem request_time (p : GraphQuestion P k) (small : k ≤ 1)
    (nd : NowhereDense K) {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → ∀ s : Simple E,
      ∀ g, ShowsGraph g E → (requestTime p s g:ℝ) ≤ C*((n:ℝ)+1)^(2+ε) := by
  obtain ⟨C,c,t⟩ := matrix_time p small nd pos
  exact ⟨C,c,fun _ _ h s _ e => t _ _ h s _ (request_steps p s e)⟩

theorem stored_questions (f : P ≃ Fin m) (p : GraphQuestion P k) (small : k ≤ 1)
    (nd : NowhereDense K) {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → ∀ s : Simple E,
      ∀ g, ShowsGraph g E →
      let t := compileTape f p s
      let b := requestedRadius p s
      let l := requestedSets p s
      let z := runSites n g (siteCode b) (l.map maskWord)
      ((requestTime p s g + installTape m t:ℕ):ℝ) ≤ C*((n:ℝ)+1)^(2+ε) ∧
      (consultTape m t:ℝ) ≤ C*((n:ℝ)+1)^(1+ε) ∧
      (∀ r ≤ b, ∀ (i : Fin l.length) x y, (z[i.val]?).map (fun a => a.bit r x y) =
        some (rankBall E (l.get i) r x y)) ∧
      ∀ a u, answerAt (executeTape (t.map relocate) (storeMarks f a)) u = true ↔
        Sat (assignment E a) p u := by
  obtain ⟨A,a,t⟩ := request_time p small nd pos
  obtain ⟨B,b,u⟩ := bit_tables f p small nd pos
  refine ⟨A+B,by positivity,?_⟩
  intro n E h s g e t' r l z
  obtain ⟨j,k,y⟩ := u n E h s
  refine ⟨?_,k.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),
    fun d v => stored_sites e l r d v,y⟩
  rw [Nat.cast_add,add_mul]
  exact add_le_add (t _ _ h s _ e) j

end
end SparseFO
