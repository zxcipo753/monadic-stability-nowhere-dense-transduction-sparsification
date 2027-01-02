module
public import SparseFO.ProbeCopies

@[expose] public section
open Function Finset
namespace SparseFO
variable {n m k : ℕ} {P I A : Type} [Fintype I] [Fintype A] [Encodable I] [Encodable A]
    (f : P ≃ Fin k) (marks : (WindowLabels I A → Finset (Fin m)) → MarkInput n P)

def calibratedWindow (t : ObjectTape n) : WindowCode n :=
  ⟨learnedCopies k n (emptyExperiment f marks) (experiments f marks),t.map relocate⟩

theorem calibrated_ticks (t : ObjectTape n) (l u : ℕ) :
    8+(calibratedWindow f marks t).steps l u ≤ 10*consultTape k t := by
  have e : learnedCopies k n (emptyExperiment f marks) (experiments f marks) =
      printCopies f (learnedPin f marks) := by
    rw [learnedCopies,printCopies]
    apply List.map_congr_left
    intro i _
    apply List.map_congr_left
    intro x _
    rw [learnedPin,Equiv.apply_symm_apply]
  rw [calibratedWindow,e]
  exact window_ticks f _ _ _ _

theorem directed_windows {E : Fin n → Fin n → Prop} {g : BitStore}
    (q : GraphQuestion P 0) (s : Simple E) (e : ShowsGraph g E) (h : JustCopies marks)
    {p : BitStore} {a : A → Finset (Fin m)} (u : SourceMarks p a)
    {d : ℕ} (W : RowTests d) (b : Fin d → Bool)
    (sat : ∀ l v, Sat (assignment E (marks (windowMarks l v a))) q Fin.elim0 ↔
      rowWindow W b l v = true) :
    let t := graphTape f q s g
    let c := calibratedWindow f marks t
    let job := descentCode (probeHeight d)
    job.eval c p 0 [] = (discoverRows W b).1 ∧
    learningTicks k n (emptyExperiment f marks) (experiments f marks) + job.steps c p 0 ≤
      k*(1+n*(5*(Fintype.card (WindowLabels I A)*m)+8)) +
      (discoverRows W b).2*(10*consultTape k t) := by
  intro t c job
  have eq : c.eval p = rowWindow W b := by
    funext l v
    apply Bool.eq_iff_iff.mpr
    refine Iff.trans ?_ (sat l v)
    dsimp only [c,calibratedWindow,WindowCode.eval,t]
    rw [learned_copies f marks h u,graph_tape f q s e]
    exact marked_tape f q (by decide) s _ Fin.elim0
  have x := descent_eval c p (probeHeight d) 0 []
  have y := descent_steps c p (probeHeight d) 0 _ (calibrated_ticks f marks t)
  rw [List.append_nil,eq] at x
  rw [eq] at y
  exact ⟨x,Nat.add_le_add (experiment_ticks f marks) y⟩

end SparseFO
