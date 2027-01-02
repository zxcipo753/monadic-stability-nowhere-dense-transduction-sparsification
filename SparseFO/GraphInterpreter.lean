module
public import SparseFO.GraphPressTime

@[expose] public section
open Function Finset
namespace SparseFO


variable {k m : ℕ} {P : Type}

/-- All graph-dependent choices are made on the unmarked file. The
numbering parameter ranges over the internal order of the finite tables.
Every order gives the same answer through the lifted evaluator. -/
theorem graph_interpreter (f : P ≃ Fin m) (p : GraphQuestion P k) (small : k ≤ 1) :
    (∀ n (E : Fin n → Fin n → Prop) (s : Simple E) g (e : ShowsGraph g E) a x,
      issuedAnswers e s f p small a x = true ↔ Sat (assignment E a) p x) ∧
    ∀ (K : ∀ X : Type, (X → X → Prop) → Prop), NowhereDense K → ∀ (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → Simple E →
      ∀ g, ShowsGraph g E → ∀ c : SheetOrder n g p,
      let height := visitHeight n g p
      let job := graphStart n g p c
      let y := job.action.out
      let t := readyOutput n g f p c
      PressRun height height.cost (readDepth n g p) ∧
      observedCode n g p = countedRecipe ((emitQuestion p).2 (readDepth n g p)) ∧
      PressRun job.action job.action.cost y ∧
      ReachesOutput assembleStep ([.visit (fun i => (f i).val) y],[]) (assemblyMoves y+1) t ∧
      ((pressTime n g f p c + installTape m t:ℕ):ℝ) ≤ C*((n:ℝ)+1)^(2+ε) ∧
      ∀ a, let input := storeMarks f a
           let v := measuredAnswer (t.map relocate) input
           ReachesOutput answerStep (beginAnswer (t.map relocate) input) v.1 v.2 ∧
           (((v.1+(m+1)*(n+1))*tapeWidth m t:ℕ):ℝ) ≤ C*((n:ℝ)+1)^(1+ε) ∧
           ∀ u, answerAt v.2 u = true ↔ Sat (assignment E a) p u := by
  refine ⟨fun _ _ s _ e => issued_answers e s f p small,?_⟩
  intro K nd ε pos
  obtain ⟨A,a,init⟩ := press_time f p small nd pos
  obtain ⟨B,b,ok⟩ := (graph_controller f p small).2 K nd ε pos (pressRate p)
  refine ⟨A+B,by positivity,?_⟩
  intro n E h s g e c height job y t
  have same : height.out = readDepth n g p := (find_height n g _).1
  have v : observedCode n g p = countedRecipe ((emitQuestion p).2 (readDepth n g p)) := by
    rw [observedCode,form_value,show (visitHeight n g p).out = readDepth n g p from same]
  refine ⟨by rw [← same]; exact press_run _,v,press_run _,?_⟩
  obtain ⟨u,d,_⟩ := press_cells e f p c
  have q : y = indexedPanel n g p u := d
  have t' : t = writeObject n g f p u := congrArg (fun w => stackAssembly w (fun i => (f i).val)) d
  rw [q,t']
  obtain ⟨trace,setup,ans⟩ := ok n E h s g e u
  refine ⟨trace,?_,?_⟩
  · rw [Nat.cast_add,add_mul]
    apply add_le_add (init n E h s g e c)
    exact (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans setup
  intro marks input r
  obtain ⟨tr,z,hits⟩ := ans marks
  exact ⟨tr,z.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),hits⟩

end SparseFO
