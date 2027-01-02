module
public import SparseFO.GraphScript

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {Q i k : ℕ} {P : Type} {F : GTest P} {u : Bool}

theorem synthesized_scans (t : TestScript ColorSource Q (AtSlot u i) F) :
    ∃ c : ℕ → ℕ, RankTracks F u (fromRecipes (generateRecipes (u := u) (i := i) t)) c := by
  let p := generateRecipes (u := u) (i := i) t
  choose c h using fun d => (compileTest (depthEngine Q 0 d) t).bound
  refine ⟨c,?_⟩
  intro n E s H d W
  obtain ⟨fit,price⟩ := h d (rankBoard s Q)
  refine ⟨fit.1,fun a => fit.2 a (fun j y => a j y = true) (fun _ _ _ => Iff.rfl),?_⟩
  change arrayWork (fromRecipes p n E s) (univ : Finset (Fin n)).card ≤ c d*(W 0+1) at price
  rwa [card_univ,Fintype.card_fin] at price

theorem synthesized_answers (p : GraphQuestion P k) (small : k ≤ 1) :
    ∃ c : ℕ → ℕ, RankTracks (topScript p).meaning true (fromRecipes (emitQuestion p).2) c ∧
      graphAnswers p (fromRecipes (emitQuestion p).2) := by
  have t := (topScript p).law
  obtain ⟨c,h⟩ := synthesized_scans (u := true) (i := 0) (topScript p).tree
  refine ⟨c,h,?_⟩
  intro n E s
  obtain ⟨fit,e,_⟩ := h n E s
  refine ⟨fit,?_⟩
  intro a w
  rw [readAll]
  split
  next u =>
    let x : Fin n := if r : 0 < k then w ⟨0,r⟩ else ⟨0,u⟩
    have eq : (fun _ : ℕ => x) ∘ (fun _ : Fin k => 0) = w := by
      funext i
      have kp := Nat.zero_lt_of_lt i.isLt
      change x = w i
      rw [show x = w ⟨0,kp⟩ by simp [x,kp]]
      exact congrArg w (Fin.ext (by simp; omega))
    have y := t (layer s univ (fun j z => a j z = true)) (fun _ => mem_univ _) (fun _ => x)
    have y' := y.trans (iff_of_eq (congrArg (Sat (graphFacts (layer s univ (fun j z => a j z = true))) p) eq))
    change FitsRows (fromRecipes (emitQuestion p).2 n E s) univ true at fit
    rw [column_univ _ fit]
    exact (e a x (fun _ => mem_univ _)).trans y'
  next u =>
    obtain rfl : n = 0 := by omega
    exact empty_question _ _ _

theorem synthesized_evaluation (p : GraphQuestion P k) (small : k ≤ 1) :
    let Q := (emitQuestion p).1
      let r := (emitQuestion p).2
      let g := fromRecipes r
      (∀ n E s, FitsRows (g n E s) univ true) ∧
      (∀ n (E : Fin n → Fin n → Prop) (s : Simple E) a w,
        (writeQuestion p (g n E s)).out a w = true ↔ Sat (assignment E a) p w) ∧
      ∀ K, NowhereDense K → ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → ∀ s : Simple E,
          let H := FreshRun E (3*Radius Q) univ
          let W := rankVolume s (Radius Q) n H
          let b := buildVisits p (g n E s)
          (∃ v, RankAccess s (Radius Q) H W v ∧
            (indexedCharge n (v+b):ℝ) ≤ C*((n:ℝ)+1)^(2+ε)) ∧
          ∀ a, (indexedCharge n (answerSteps (g n E s) a):ℝ) ≤ C*((n:ℝ)+1)^(1+ε) := by
  intro Q r
  obtain ⟨c,t,h⟩ := synthesized_answers p small
  let g := fromRecipes r
  refine ⟨fun n E s => (h n E s).1,fun n E s a w => ?_,?_⟩
  · rw [question_read]
    exact (h n E s).2 a w
  intro K nd ε pos
  obtain ⟨D,d,r⟩ := rank_work t nd (half_pos pos)
  obtain ⟨B,b,w⟩ := rank_preprocessing nd (Radius Q) (half_pos pos)
  have log : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let T := 1/(ε/2*Real.log 2)+1
  refine ⟨max ((B+(9*D+1))*T) ((3*D+1)*T),by unfold T; positivity,?_⟩
  intro n E mem s H W a
  obtain ⟨v,j⟩ := rank_tree (rank_volume s H n (by simp))
  have f := (h n E s).1
  have u := r n E mem s
  have l := add_le_add (w _ _ mem s W v j) (build_space (half_pos pos) p f u)
  rw [← add_mul,← Nat.cast_add] at l
  refine ⟨⟨v,j,(index_slack pos l).trans (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (by positivity))⟩,fun z => ?_⟩
  exact (index_slack pos (array_linear (half_pos pos) f u z)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end
end SparseFO
