module
public import SparseFO.AnswerFills
public import SparseFO.AnswerRegisters

@[expose] public section
open Function Finset
namespace SparseFO
variable {n k : ℕ} {y : Array Bool}

theorem min_port_le (v : OpenRows ℕ) (l : List (Fin n × WirePort ℕ ℕ)) :
    minPort v l ≤ n := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    obtain ⟨x,t⟩ := a
    rw [minPort]
    cases portRead v t
    · exact ih
    exact (min_le_right _ _).trans ih

theorem key_count (l : List (Fin n × WirePort ℕ ℕ)) :
    l.length ≤ (l.map fun z => 1+pinVisits (fun _ => 0) z.2).sum := by
  induction l with
  | nil => exact le_rfl
  | cons _ _ ih => rw [List.length_cons,List.map_cons,List.sum_cons]; omega

theorem answer_opcode (op : TapeOp n ℕ (Array Bool)) (t : ReadyTape n) (s : TapeState)
    (h : AnswersIn (.dispatch,t,oneTick s op) k y) :
    AnswersIn (.dispatch,op::t,s) (4*opcodeTicks (fun _ => 0) (fun _ => 0) op + k) y := by
  cases op with
  | put b l =>
    rw [oneTick] at h
    rw [opcodeTicks]
    refine answer_next rfl (answer_fill (k := k) t s (b::l) #[] ?_) ?_
    · simpa only [List.map_cons,Array.empty_append,rowImage] using h
    rw [List.map_cons,List.sum_cons]
    omega
  | fetch keys b l =>
    have j := key_count keys
    rw [oneTick] at h
    rw [opcodeTicks]
    refine answer_next rfl (answer_select t s n le_rfl keys (b::l)
      (answer_copy (k := k) t s _ _ #[] ?_)) ?_
    · simpa only [min_eq_right (min_port_le _ _),List.map_cons,Array.empty_append,rowImage] using h
    simp only [List.length_cons,List.map_const',List.sum_replicate,nsmul_eq_mul,Nat.cast_id]
    omega
  | choose z =>
    rw [oneTick] at h
    rw [opcodeTicks]
    exact answer_next rfl h (by omega)
  | enter m =>
    rw [oneTick] at h
    rw [opcodeTicks]
    refine answer_next rfl (answer_pop (k := k) t m s.regs s.saved s.stack #[] ?_) (by omega)
    simpa only [Array.empty_append] using h
  | leave =>
    rw [oneTick] at h
    rw [opcodeTicks]
    exact answer_next rfl h (by omega)

end SparseFO
