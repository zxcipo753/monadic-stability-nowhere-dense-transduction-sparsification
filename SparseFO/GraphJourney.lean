module
public import SparseFO.WalkBudget
public import SparseFO.ArrayAnswers

@[expose] public section
open Function Finset
namespace SparseFO
noncomputable section
variable {n k m : ℕ} {P : Type} {E : Fin n → Fin n → Prop} {g : BitStore}

/-- Select the requested length of the distance table from the
computed depth. The graph argument is a bit array. -/
def journey (n : ℕ) (g : BitStore) (p : GraphQuestion P k) :=
  let u := graphWalk n g (Radius (emitQuestion p).1)
  let b := callWidth p (fun _ => 0) u.1 - 2
  (b,u.2,runSites n g (siteCode b) u.2)

def journeyVisits (n : ℕ) (g : BitStore) (p : GraphQuestion P k) :=
  let t := journey n g p
  graphWalkVisits n g (Radius (emitQuestion p).1) + siteSteps n g (siteCode t.1) t.2.1

def journeyTime (n : ℕ) (g : BitStore) (p : GraphQuestion P k) :=
  let z := journeyVisits n g p
  32*z*BinaryLength (5*z+n+1)

theorem journey_result (e : ShowsGraph g E) (s : Simple E) (p : GraphQuestion P k) :
    let J := journey n g p
    let l := requestedSets p s
    J.1 = requestedRadius p s ∧ J.2.1 = l.map maskWord ∧
      ∀ r ≤ J.1, ∀ (i : Fin l.length) x y, (J.2.2[i.val]?).map (fun z => z.bit r x y) =
        some (rankBall E (l.get i) r x y) := by
  simp only [journey,graph_walk (Q := (emitQuestion p).1) e s]
  exact ⟨rfl,rfl,fun r v => stored_sites e _ _ r v⟩

theorem journey_visits (e : ShowsGraph g E) (s : Simple E) (p : GraphQuestion P k) :
    journeyVisits n g p ≤ 48*(materialize p (fun _ => 0) s * cellWidth p (fun _ => 0) s) := by
  have a := graph_walk_visits e s p
  have u := Nat.le_mul_of_pos_right (materialize p (fun _ => 0) s)
    (show 0 < cellWidth p (fun _ => 0) s by unfold cellWidth BinaryLength; omega)
  have v := request_steps p s e
  obtain ⟨d,w,_⟩ := journey_result e s p
  dsimp only [journeyVisits]
  rw [d,w]
  unfold requestSteps at v
  omega

variable {K : ∀ X : Type, (X → X → Prop) → Prop}

theorem journey_time (p : GraphQuestion P k) (small : k ≤ 1)
    (nd : NowhereDense K) {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → Simple E →
      ∀ g, ShowsGraph g E → (journeyTime n g p:ℝ) ≤ C*((n:ℝ)+1)^(2+ε) := by
  obtain ⟨A,a,t⟩ := (cached_evaluation p small).2 (fun _ => 0) K nd _ (half_pos pos)
  obtain ⟨B,b,w⟩ := directory_width_bound (half_pos pos) (by positivity : (0:ℝ) ≤ 48*A)
  refine ⟨32*(48*A*B),by positivity,?_⟩
  intro n E m s g e
  have j := Nat.cast_le (α := ℝ) |>.mpr (journey_visits e s p)
  rw [Nat.cast_mul,Nat.cast_ofNat] at j
  have u := j.trans (mul_le_mul_of_nonneg_left (t _ _ m s).1 (by positivity))
  rw [← mul_assoc] at u
  rw [journeyTime,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,mul_assoc, mul_assoc 32]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (mul_le_mul u (w _ _ u) (by positivity) (by positivity)).trans
  rw [mul_mul_mul_comm,← Real.rpow_add (by positivity),show (2:ℝ)+ε/2+ε/2 = 2+ε by ring]

theorem journey_answers (f : P ≃ Fin m) (p : GraphQuestion P k) (small : k ≤ 1)
    (nd : NowhereDense K) {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → ∀ s : Simple E,
      ∀ g, ShowsGraph g E →
      let t := graphTape f p s g
      let J := journey n g p
      let l := requestedSets p s
      ((journeyTime n g p + (storeTime p s g + installTape m t):ℕ):ℝ) ≤ C*((n:ℝ)+1)^(2+ε) ∧
      (consultTape m t:ℝ) ≤ C*((n:ℝ)+1)^(1+ε) ∧
      J.1 = requestedRadius p s ∧ J.2.1 = l.map maskWord ∧
      (∀ r ≤ J.1, ∀ (i : Fin l.length) x y, (J.2.2[i.val]?).map (fun z => z.bit r x y) =
        some (rankBall E (l.get i) r x y)) ∧
      ∀ a u, answerAt (executeTape (t.map relocate) (storeMarks f a)) u = true ↔
        Sat (assignment E a) p u := by
  obtain ⟨A,a,t⟩ := journey_time p small nd pos
  obtain ⟨B,b,u⟩ := array_answers f p small nd pos
  refine ⟨A+B,by positivity,?_⟩
  intro n E h s g e
  obtain ⟨j,z,y⟩ := u n E h s g e
  obtain ⟨d,w,o⟩ := journey_result e s p
  refine ⟨?_,z.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),d,w,o,y⟩
  rw [Nat.cast_add,add_mul]
  exact add_le_add (t _ _ h s _ e) j

end
end SparseFO
