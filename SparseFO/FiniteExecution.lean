module
public import SparseFO.PostfixWriter

@[expose] public section
open Function Finset
namespace SparseFO
variable {X : Type*} {Y : Type}

/-- A trace includes the last transition, which delivers the result.
No witness of termination is read by the transition function. -/
inductive ReachesOutput (step : X → Y ⊕ X) : X → ℕ → Y → Prop where
  | last {s y} (h : step s = .inl y) : ReachesOutput step s 1 y
  | next {s u k y} (h : step s = .inr u) (t : ReachesOutput step u k y) :
      ReachesOutput step s (k+1) y

variable {step : X → Y ⊕ X} {x u : X} {k : ℕ} {y : Y}

abbrev StopsAt (step : X → Y ⊕ X) (x : X) := ∃ k y, ReachesOutput step x k y

theorem output_unique (h : ReachesOutput step x k y) {j : ℕ} {z : Y}
    (p : ReachesOutput step x j z) : k = j ∧ y = z := by
  induction h generalizing j with
  | last e =>
    cases p with
    | last f => exact ⟨rfl,Sum.inl.inj (e.symm.trans f)⟩
    | next f _ => simp [e] at f
  | next e _ ih =>
    cases p with
    | last f => simp [e] at f
    | next f t =>
      obtain rfl := Sum.inr.inj (e.symm.trans f)
      exact ⟨congrArg Nat.succ (ih t).1,(ih t).2⟩

theorem stop_next (h : StopsAt step x) (e : step x = .inr u) : StopsAt step u := by
  obtain ⟨k,y,t⟩ := h
  cases t with
  | last f => simp [e] at f
  | next f t =>
    obtain rfl := Sum.inr.inj (e.symm.trans f)
    exact ⟨_,_,t⟩

noncomputable def remainingMoves (h : StopsAt step x) : ℕ := h.choose

theorem remaining_moves (h : StopsAt step x) (t : ReachesOutput step x k y) :
    remainingMoves h = k :=
  (output_unique h.choose_spec.choose_spec t).1

theorem less_moves (h : StopsAt step x) (e : step x = .inr u) :
    remainingMoves (stop_next h e) < remainingMoves h := by
  obtain ⟨i,z,p⟩ := stop_next h e
  rw [remaining_moves h (.next e p),remaining_moves (stop_next h e) p]
  omega

def runUntil (step : X → Y ⊕ X) (x : X) (h : StopsAt step x) : Y :=
  match e : step x with
  | .inl z => z
  | .inr u => runUntil step u (stop_next h e)
termination_by remainingMoves h
decreasing_by exact less_moves _ e

theorem run_until (h : StopsAt step x) (t : ReachesOutput step x k y) :
    runUntil step x h = y := by
  induction t with
  | last e => rw [runUntil]; split <;> simp_all
  | next e _ ih =>
    rw [runUntil]
    split
    next f => simp [e] at f
    next f =>
      obtain rfl := Sum.inr.inj (e.symm.trans f)
      exact ih _

end SparseFO
