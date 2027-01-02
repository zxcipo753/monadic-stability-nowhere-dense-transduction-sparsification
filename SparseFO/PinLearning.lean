module
public import SparseFO.CompiledWindows

@[expose] public section
open Function Finset
namespace SparseFO
variable {n m k : ℕ} {P U I A : Type}

abbrev PinSamples := List (EndpointBit × BitStore)

/-- First try the empty marking. On a zero there, search the single-bit
experiments for a source of this particular output pin. -/
inductive LearnOp where
  | scan (slot vertex : ℕ)
  | emptyTest (slot vertex : ℕ) (no : LearnOp)

def seekPin (j i : ℕ) : PinSamples → EndpointBit
  | [] => .fixed false
  | (t,a)::l => if readStore a j i then t else seekPin j i l

def seekTicks (j i : ℕ) : PinSamples → ℕ
  | [] => 1
  | (_,a)::l => 5 + if readStore a j i then 1 else seekTicks j i l

def LearnOp.eval (base : BitStore) (l : PinSamples) : LearnOp → EndpointBit
  | .scan j i => seekPin j i l
  | .emptyTest j i q => if readStore base j i then .fixed true else q.eval base l

def LearnOp.ticks (base : BitStore) (l : PinSamples) : LearnOp → ℕ
  | .scan j i => seekTicks j i l
  | .emptyTest j i q => 5 + if readStore base j i then 1 else q.ticks base l

def learnOp (j i : ℕ) := LearnOp.emptyTest j i (.scan j i)

theorem seek_ticks (j i : ℕ) (l : PinSamples) : seekTicks j i l ≤ 5*l.length+1 := by
  induction l with
  | nil => exact le_rfl
  | cons p l ih =>
    rcases p with ⟨q,d⟩
    rw [seekTicks,List.length_cons]
    split <;> omega

theorem learn_ticks (j i : ℕ) (a : BitStore) (l : PinSamples) :
    (learnOp j i).ticks a l ≤ 5*l.length+6 := by
  have t := seek_ticks j i l
  rw [learnOp,LearnOp.ticks,LearnOp.ticks]
  split <;> omega

theorem seek_null (j i : ℕ) (l : PinSamples) (h : ∀ p ∈ l, readStore p.2 j i = false) :
    seekPin j i l = .fixed false := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨t,d⟩
    rw [seekPin,ite_eq_right (by simp [show readStore d j i = false from h _ List.mem_cons_self])]
    exact ih (fun x u => h x (List.mem_cons_of_mem _ u))

theorem seek_source (j i : ℕ) (l : PinSamples) (t : EndpointBit)
    (good : ∀ p ∈ l, readStore p.2 j i = true → p.1 = t)
    (hit : ∃ p ∈ l, readStore p.2 j i = true) :
    seekPin j i l = t := by
  induction l with
  | nil => simp at hit
  | cons p l ih =>
    rcases p with ⟨q,d⟩
    rw [seekPin]
    split
    next u => exact good _ List.mem_cons_self u
    next u =>
      apply ih (fun x m => good x (List.mem_cons_of_mem _ m))
      obtain ⟨x,m,a⟩ := hit
      rcases List.mem_cons.mp m with rfl|m
      · exact False.elim (u a)
      exact ⟨x,m,a⟩

def learnedCopies (k n : ℕ) (base : BitStore) (l : PinSamples) :=
  (List.finRange k).map fun j => (List.finRange n).map fun i =>
    (learnOp j.val i.val).eval base l

def learningTicks (k n : ℕ) (base : BitStore) (l : PinSamples) :=
  ((List.finRange k).map fun j => 1 +
    ((List.finRange n).map fun i => 2+(learnOp j.val i.val).ticks base l).sum).sum

theorem learning_ticks (a : BitStore) (l : PinSamples) :
    learningTicks k n a l ≤ k*(1+n*(5*l.length+8)) := by
  rw [learningTicks]
  apply (list_ceiling _ _ (1+n*(5*l.length+8)) ?_).trans (by rw [List.length_finRange])
  intro j
  apply Nat.add_le_add_left
  apply (list_ceiling _ _ (5*l.length+8) ?_).trans (by rw [List.length_finRange])
  intro i
  have := learn_ticks j.val i.val a l
  omega

end SparseFO
