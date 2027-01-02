module
public import SparseFO.IntervalPainting

@[expose] public section
open Function Finset
namespace SparseFO
variable {n i j k : ℕ} {c : WindowCode n} {p : BitStore} {y : List ℕ}

theorem visit_interval (d : Descent) (l : ℕ) (t : PendingTests) (s : List ℕ)
    (h : IntervalRun c p (.visit t (d.eval c p l s)) k y) :
    IntervalRun c p (.visit ((d,l)::t) s) (d.steps c p l + k) y := by
  induction d generalizing t l s k with
  | single =>
    rw [Descent.steps]
    apply run_interval
    rw [continueTests,endPoint]
    rw [Descent.eval] at h
    split <;> rename_i e
    · rw [ite_eq_left e] at h
      exact h
    rw [ite_eq_right e] at h
    exact h
  | split a q ih =>
    rw [Descent.steps,add_assoc]
    apply run_interval
    rw [continueTests,endPoint]
    rw [Descent.eval] at h
    split <;> rename_i e
    · rw [ite_eq_left e] at h
      rw [add_assoc]
      exact ih (l+a) ((q,l)::t) s (ih l t (q.eval c p (l+a) s) h)
    rw [ite_eq_right e] at h
    rw [zero_add]
    exact h

theorem interval_execution (d : Descent) (c : WindowCode n) (p : BitStore) :
    IntervalRun c p (.visit [(d,0)] []) (d.steps c p 0 + 1) (d.eval c p 0 []) :=
  visit_interval d 0 [] [] ⟨1,le_rfl,.last rfl⟩

theorem interval_stops (d : Descent) (c : WindowCode n) (p : BitStore) :
    StopsAt (intervalStep c p) (.visit [(d,0)] []) := by
  obtain ⟨i,_,r⟩ := interval_execution d c p
  exact ⟨i,_,r⟩

def visitRows (d : Descent) (c : WindowCode n) (p : BitStore) :=
  timeRun (intervalStep c p) (.visit [(d,0)] []) (interval_stops d c p)

theorem visit_rows (d : Descent) (c : WindowCode n) (p : BitStore) :
    let r := visitRows d c p
    ReachesOutput (intervalStep c p) (.visit [(d,0)] []) r.1 r.2 ∧
      r.2 = d.eval c p 0 [] ∧ r.1 ≤ d.steps c p 0+1 := by
  obtain ⟨i,h,u⟩ := interval_execution d c p
  dsimp only [visitRows]
  rw [time_run (interval_stops d c p) u]
  exact ⟨u,rfl,h⟩

end SparseFO
