module
public import SparseFO.GraphOrder
public import SparseFO.RecursiveSizes

@[expose] public section
open Function Finset
namespace SparseFO
variable {n : ℕ} {G : Fin n → Fin n → Prop}

abbrev AdjLists (n : ℕ) := Fin n → List (Fin n)

structure ListsFor (G : Fin n → Fin n → Prop) (A : AdjLists n) : Prop where
  nodup : ∀ y, (A y).Nodup
  exactAt : ∀ x y, x ∈ A y ↔ G x y

abbrev PathRow (n : ℕ) := Vector (Option (List (Fin n))) n

def pathStep (A : AdjLists n) (v : PathRow n) (y : Fin n) : Option (List (Fin n)) :=
  match v.get y with
  | some p => some p
  | none =>
    match (A y).find? (fun z => (v.get z).isSome) with
    | none => none
    | some z => (v.get z).map (y :: ·)

/-- Freeze the preceding vector for a whole pass, so that an update
cannot propagate more than one edge irrespective of enumeration. -/
def pathRow (A : AdjLists n) (x : Fin n) : ℕ → PathRow n
  | 0 => Vector.ofFn fun y => if x = y then some [x] else none
  | r+1 => Vector.ofFn (pathStep A (pathRow A x r))

def pathTable (A : AdjLists n) (r : ℕ) := Vector.ofFn fun x => pathRow A x r

def ballBits (A : AdjLists n) (r : ℕ) :=
  let T := pathTable A r
  fun x y => ((T.get x).get y).isSome

theorem vector_read {Y : Type} (p : Fin n → Y) (x : Fin n) :
    (Vector.ofFn p).get x = p x := Vector.getElem_ofFn x.isLt

variable {A : AdjLists n} (h : ListsFor G A)
include h

theorem path_step (v : PathRow n) (y : Fin n) :
    (pathStep A v y).isSome = true ↔
      (v.get y).isSome = true ∨ ∃ z, (v.get z).isSome = true ∧ G z y := by
  unfold pathStep
  cases v.get y with
  | some => simp
  | none =>
    simp only [Option.isSome_none,Bool.false_eq_true,false_or]
    cases e : (A y).find? (fun z => (v.get z).isSome) with
    | none =>
      have u := List.find?_eq_none.mp e
      exact iff_of_false Bool.false_ne_true (fun ⟨z,t,g⟩ => by
        have := u z ((h.exactAt z y).mpr g)
        simp [t] at this)
    | some z =>
      have t : (v.get z).isSome = true := List.find?_some (p := fun z => (v.get z).isSome) e
      exact iff_of_true (by simp [t]) ⟨z,t,(h.exactAt z y).mp (List.mem_of_find?_eq_some e)⟩

theorem path_row (r : ℕ) (x y : Fin n) :
    ((pathRow A x r).get y).isSome = true ↔ ClosedBall G r x y := by
  induction r generalizing y with
  | zero =>
    simp only [pathRow,vector_read,ClosedBall,Within]
    split <;> simp_all
  | succ r ih =>
    rw [pathRow,vector_read,path_step h]
    simp only [ih,ClosedBall,Within,true_and]

theorem ball_bits (r : ℕ) : BitRelation (ballBits A r) = ClosedBall G r := by
  funext x y
  apply propext
  simpa only [BitRelation,ballBits,pathTable,vector_read] using path_row h r x y

end SparseFO
