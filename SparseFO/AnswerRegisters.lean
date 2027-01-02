module
public import SparseFO.AnswerControl

@[expose] public section
open Function Finset
namespace SparseFO
variable {n k : ℕ} (t : ReadyTape n) (s : TapeState) {y : Array Bool}

theorem answer_select (i : ℕ) (bound : i ≤ n) (l : List (Fin n × WirePort ℕ ℕ)) (a : List (Array Bool))
    (h : AnswersIn (.copy #[] (min i (minPort (readStore s.regs) l)) a,t,s) k y) :
    AnswersIn (.select i l a,t,s) (l.length+1+k) y := by
  induction l generalizing i with
  | nil =>
    rw [minPort] at h
    rw [min_eq_left bound] at h
    exact answer_next rfl h (by simp [add_comm])
  | cons x l ih =>
    rw [List.length_cons]
    obtain ⟨z,v⟩ := x
    rw [minPort] at h
    have u := ih (cond (portRead (readStore s.regs) v) (min z.val i) i)
    refine answer_next rfl (u ?_ ?_) (by omega)
    · cases portRead (readStore s.regs) v <;> simp; omega
    cases e : portRead (readStore s.regs) v <;> simp only [e,Bool.cond_false,Bool.cond_true] at h ⊢
    · exact h
    rw [min_comm z.val i,min_assoc]
    exact h

theorem answer_pop (i : ℕ) (u : BitStore) (v : List BitStore)
    (l : List (Array Bool)) (a : BitStore)
    (h : AnswersIn (.dispatch,t,⟨a ++ (l.take i).toArray,l.drop i,u::v⟩) k y) :
    AnswersIn (.pop a i,t,⟨u,l,v⟩) (i+1+k) y := by
  induction i generalizing a l with
  | zero =>
    simp only [List.take_zero,List.drop_zero,Array.append_empty] at h
    exact answer_next rfl h (by omega)
  | succ i ih =>
    cases l with
    | nil =>
      simp only [List.take_nil,List.drop_nil,Array.append_empty] at h
      exact answer_next rfl h (by omega)
    | cons b l =>
      rw [List.take_succ_cons,List.drop_succ_cons,← answer_extend] at h
      exact answer_next rfl (ih _ _ h) (by omega)

end SparseFO
