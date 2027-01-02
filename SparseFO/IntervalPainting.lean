module
public import SparseFO.IntervalControl

@[expose] public section
open Function Finset
namespace SparseFO
variable {n i j k : ℕ} {c : WindowCode n} {p : BitStore} {y : List ℕ}

variable (d : Descent) (l : ℕ) (t : PendingTests) (s : List ℕ)

theorem endpoint_lower (q : EndpointBit) (l u : ℕ) : 1 ≤ q.steps l u := by
  cases q <;> simp only [EndpointBit.steps] <;> try split_ifs
  all_goals decide

theorem paint_row (r : List EndpointBit) (w : CopyProgram) (a : BitStore) (b : Array Bool)
    (h : IntervalRun c p (.paint d l t s w
      (a.push (b ++ (r.map (EndpointBit.eval p l (endPoint l d))).toArray)) #[]) k y) :
    IntervalRun c p (.paint d l t s (r::w) a b)
      (1+(r.map (EndpointBit.steps l (endPoint l d))).sum+k) y := by
  induction r generalizing b with
  | nil =>
    simp only [List.map_nil,Array.append_empty] at h
    exact interval_next rfl h (by simp [add_comm])
  | cons q r ih =>
    rw [List.map_cons,← answer_extend] at h
    have j := endpoint_lower q l (endPoint l d)
    rw [List.map_cons,List.sum_cons]
    exact interval_next rfl (ih _ h) (by omega)

theorem interval_paint (w : CopyProgram) (a : BitStore)
    (h : IntervalRun c p (.read d l t s (beginAnswer c.check
      (a ++ paintProgram p l (endPoint l d) w))) k y) :
    IntervalRun c p (.paint d l t s w a #[]) (paintSteps l (endPoint l d) w+1+k) y := by
  induction w generalizing a with
  | nil =>
    simp only [paintProgram,List.map_nil,Array.append_empty] at h
    exact interval_next rfl h (by omega)
  | cons r w ih =>
    rw [paintProgram,List.map_cons,← answer_extend] at h
    rw [paintSteps,List.map_cons,List.sum_cons,add_assoc,add_assoc]
    exact paint_row d l t s r w a #[] (by rw [Array.empty_append,← add_assoc]; exact ih _ h)

theorem run_interval (h : IntervalRun c p
    (continueTests d l t s (c.eval p l (endPoint l d))) k y) :
    IntervalRun c p (.visit ((d,l)::t) s) (8+c.steps l (endPoint l d)+k) y := by
  let a := paintProgram p l (endPoint l d) c.paint
  obtain ⟨i,r,u⟩ := answer_dispatch c.check ⟨a,[],[]⟩
  have m : IntervalRun c p (.read d l t s (beginAnswer c.check a)) (i+k) y :=
    interval_read d l t s u h
  have v := interval_paint (c := c) (p := p) (k := i+k) (y := y) d l t s c.paint #[]
    (by rw [Array.empty_append]; exact m)
  rw [WindowCode.steps]
  exact interval_next rfl v (by omega)

end SparseFO
