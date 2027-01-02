module
public import SparseFO.AnswerExecution

@[expose] public section
open Function Finset
namespace SparseFO
variable {k m n : ℕ} {P : Type} {g : BitStore} {E : Fin n → Fin n → Prop}

def answerRow (t : ReadyTape n) (a : BitStore) :=
  runUntil answerStep (beginAnswer t a) (answer_stops t a)

theorem answer_row (t : ReadyTape n) (a : BitStore) :
    answerRow t a = executeTape t a := by
  obtain ⟨_,_,p⟩ := answer_dispatch t ⟨a,[],[]⟩
  exact run_until _ p

def runStored (e : ShowsGraph g E) (s : Simple E) (f : P ≃ Fin m)
    (p : GraphQuestion P k) (small : k ≤ 1) :=
  (storeQuestion n g f p).lift (fun t (a : MarkInput n P) =>
    let row := answerRow t.val (storeMarks f a)
    fun u : Fin k → Fin n => answerAt row u) (by
      rintro ⟨_,c,rfl⟩ ⟨_,d,rfl⟩
      funext a u
      dsimp only
      rw [answer_row,answer_row]
      exact Bool.eq_iff_iff.mpr ((answer_stored e s f p small c a u).trans
        (answer_stored e s f p small d a u).symm))

theorem run_stored (e : ShowsGraph g E) (s : Simple E) (f : P ≃ Fin m)
    (p : GraphQuestion P k) (small : k ≤ 1) (a : MarkInput n P) (x : Fin k → Fin n) :
    runStored e s f p small a x = true ↔ Sat (assignment E a) p x := by
  unfold runStored
  generalize storeQuestion n g f p = t
  induction t using Trunc.ind with
  | _ t =>
    obtain ⟨_,c,rfl⟩ := t
    change answerAt (answerRow _ _) _ = true ↔ _
    rw [answer_row]
    exact answer_stored e s f p small c a x

/-- Neither compilation nor execution consults the class. The compiled
tape exists before the assignment. The query trace produces a whole row
and is shared by every requested vertex. -/
theorem graph_controller (f : P ≃ Fin m) (p : GraphQuestion P k) (small : k ≤ 1) :
    (∀ n (E : Fin n → Fin n → Prop) (s : Simple E) g (e : ShowsGraph g E) a u,
      runStored e s f p small a u = true ↔ Sat (assignment E a) p u) ∧
    ∀ (K : ∀ X : Type, (X → X → Prop) → Prop), NowhereDense K →
    ∀ (ε : ℝ), 0 < ε → ∀ fee : ℕ → ℕ,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → Simple E →
      ∀ g, ShowsGraph g E → ∀ c : CodeOrders n g p,
      let t := writeObject n g f p c
      let y := indexedPanel n g p c
      ReachesOutput assembleStep ([.visit (fun i => (f i).val) y],[]) (assemblyMoves y+1) t ∧
      ((setupTime fee n g f p c + installTape m t:ℕ):ℝ) ≤ C*((n:ℝ)+1)^(2+ε) ∧
      ∀ a, let input := storeMarks f a
           let v := measuredAnswer (t.map relocate) input
           ReachesOutput answerStep (beginAnswer (t.map relocate) input) v.1 v.2 ∧
           (((v.1+(m+1)*(n+1))*tapeWidth m t:ℕ):ℝ) ≤ C*((n:ℝ)+1)^(1+ε) ∧
           ∀ u, answerAt v.2 u = true ↔ Sat (assignment E a) p u := by
  refine ⟨fun _ _ s _ e => run_stored e s f p small,?_⟩
  intro K nd ε pos fee
  obtain ⟨C,h,cost⟩ := (graph_evaluation f p small).2 K nd ε pos fee
  refine ⟨C,h,?_⟩
  intro n E mem s g e c t y
  obtain ⟨trace,setup,read,ok⟩ := cost n E mem s g e c
  refine ⟨trace,setup,?_⟩
  intro a input v
  obtain ⟨exec,r,_⟩ := answer_execution (t.map relocate) input
  refine ⟨exec,(Nat.cast_le.mpr (answer_width t input m)).trans read,?_⟩
  dsimp only [v]
  rw [r]
  exact ok a

end SparseFO
