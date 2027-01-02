module
public import SparseFO.AnswerControl

@[expose] public section
open Function Finset
namespace SparseFO
variable {n k : ℕ} (t : ReadyTape n) (s : TapeState) {y : Array Bool}

theorem answer_cell (a : Array Bool) (z : CellMux ℕ ℕ) (l : List (CellMux ℕ ℕ))
    (h : AnswersIn (.fill (a.push (evalCell (readStore s.regs) z)) l,t,s) k y) :
    AnswersIn (.fill a (z::l),t,s) (gateVisits (fun _ => 0) z+k) y := by
  induction z with
  | wire v =>
    rw [gateVisits]
    exact answer_next rfl h (by omega)
  | mux v p q hp hq =>
    rw [evalCell] at h
    rw [gateVisits]
    have e : answerStep (.fill a (.mux v p q::l),t,s) =
        .inr (.fill a (cond (portRead (readStore s.regs) v) p q::l),t,s) := rfl
    cases g : portRead (readStore s.regs) v <;> rw [g] at h e
    · exact answer_next e (hq h) (by omega)
    exact answer_next e (hp h) (by omega)

theorem answer_fill (l : List (CellMux ℕ ℕ)) (a : Array Bool)
    (h : AnswersIn (.dispatch,t,{s with stack :=
      (a ++ (l.map (evalCell (readStore s.regs))).toArray) :: s.stack}) k y) :
    AnswersIn (.fill a l,t,s)
      ((l.map (fun z => 1+gateVisits (fun _ => 0) z)).sum+1+k) y := by
  induction l generalizing a with
  | nil =>
    simp only [List.map_nil,Array.append_empty] at h
    exact answer_next rfl h (by simp [add_comm])
  | cons b l ih =>
    rw [List.map_cons,← answer_extend] at h
    rw [List.map_cons,List.sum_cons]
    obtain ⟨i,r,v⟩ := answer_cell t s a b l (ih _ h)
    exact ⟨i,by omega,v⟩

theorem answer_copy (i : ℕ) (l : List (Array Bool)) (a : Array Bool)
    (h : AnswersIn (.dispatch,t,{s with stack :=
      (a ++ (l.map (fun b => rowRead b i)).toArray) :: s.stack}) k y) :
    AnswersIn (.copy a i l,t,s) (l.length+1+k) y := by
  induction l generalizing a with
  | nil =>
    simp only [List.map_nil,Array.append_empty] at h
    exact answer_next rfl h (by simp [add_comm])
  | cons b l ih =>
    rw [List.map_cons,← answer_extend] at h
    rw [List.length_cons]
    exact answer_next rfl (ih _ h) (by omega)

end SparseFO
