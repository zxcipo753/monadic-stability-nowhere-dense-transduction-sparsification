module
public import SparseFO.GraphPress
public import SparseFO.GraphController

@[expose] public section
open Function Finset
namespace SparseFO


variable {n k m : ℕ} {P : Type} {K : ∀ X : Type, (X → X → Prop) → Prop}

noncomputable def pressTime (n : ℕ) (g : BitStore) (f : P ≃ Fin m) (p : GraphQuestion P k)
    (a : SheetOrder n g p) :=
  let v := pressCells n g f p a
  32*v*BinaryLength (5*v+n+1)

theorem press_time (f : P ≃ Fin m) (p : GraphQuestion P k) (small : k ≤ 1)
    (nd : NowhereDense K) {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → Simple E →
      ∀ g, ShowsGraph g E → ∀ a : SheetOrder n g p,
        (pressTime n g f p a:ℝ) ≤ C*((n:ℝ)+1)^(2+ε) := by
  obtain ⟨A,a,t⟩ := preparation_cells p small (pressRate p) nd (half_pos pos)
  obtain ⟨B,b,w⟩ := directory_width_bound (half_pos pos) (by positivity : (0:ℝ) ≤ 48*A)
  refine ⟨32*(48*A*B),by positivity,?_⟩
  intro n E m s g e j
  obtain ⟨c,_,bound⟩ := press_cells e f p j
  have le : pressCells n g f p j ≤ 48 * preparationCells (pressRate p) s g p c := by
    have := setup_cells e s (pressRate p) f p c
    omega
  have v := Nat.cast_le (α := ℝ) |>.mpr le
  rw [Nat.cast_mul,Nat.cast_ofNat] at v
  have u := v.trans (mul_le_mul_of_nonneg_left (t n E m s g e c) (by positivity))
  rw [← mul_assoc] at u
  rw [pressTime,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,mul_assoc,mul_assoc 32]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (mul_le_mul u (w _ _ u) (by positivity) (by positivity)).trans
  rw [mul_mul_mul_comm,← Real.rpow_add (by positivity),show (2:ℝ)+ε/2+ε/2 = 2+ε by ring]

def readyOutput (n : ℕ) (g : BitStore) (f : P ≃ Fin m) (p : GraphQuestion P k)
    (a : SheetOrder n g p) :=
  stackAssembly (graphStart n g p a).action.out (fun j => (f j).val)

theorem ready_output {g : BitStore} {E : Fin n → Fin n → Prop} (e : ShowsGraph g E)
    (s : Simple E) (f : P ≃ Fin m) (p : GraphQuestion P k) (small : k ≤ 1)
    (a : SheetOrder n g p) (b : MarkInput n P) (u : Fin k → Fin n) :
    answerAt (answerRow ((readyOutput n g f p a).map relocate) (storeMarks f b)) u = true ↔
      Sat (assignment E b) p u := by
  obtain ⟨c,h,_⟩ := press_cells e f p a
  rw [readyOutput,h,answer_row]
  exact answer_stored e s f p small c b u

def issuedAnswers {g : BitStore} {E : Fin n → Fin n → Prop} (e : ShowsGraph g E)
    (s : Simple E) (f : P ≃ Fin m) (p : GraphQuestion P k) (small : k ≤ 1) :=
  (binderFiles (observedCode n g p).1).lift (fun a (b : MarkInput n P) =>
    let row := answerRow ((readyOutput n g f p a).map relocate) (storeMarks f b)
    fun u : Fin k → Fin n => answerAt row u) (by
      intro a v
      funext b u
      exact Bool.eq_iff_iff.mpr ((ready_output e s f p small a b u).trans
        (ready_output e s f p small v b u).symm))

theorem issued_answers {g : BitStore} {E : Fin n → Fin n → Prop} (e : ShowsGraph g E)
    (s : Simple E) (f : P ≃ Fin m) (p : GraphQuestion P k) (small : k ≤ 1)
    (b : MarkInput n P) (u : Fin k → Fin n) :
    issuedAnswers e s f p small b u = true ↔ Sat (assignment E b) p u := by
  unfold issuedAnswers
  generalize binderFiles (observedCode n g p).1 = z
  induction z using Trunc.ind with
  | _ a => exact ready_output e s f p small a b u

end SparseFO
