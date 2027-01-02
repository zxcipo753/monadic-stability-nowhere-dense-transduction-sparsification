module
public import SparseFO.RankedRows

@[expose] public section
open Function Finset
namespace SparseFO
variable {I B : Type} [DecidableEq I]

def assocGet (key : I) (fallback : I → B) : List (I × B) → B
  | [] => fallback key
  | (i,v)::l => if i = key then v else assocGet key fallback l

theorem mapped_get (key : I) (f : I → B) (l : List I) :
    assocGet key f (l.map (fun i => (i,f i))) = f key := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,assocGet,ih]
    split
    next h => rw [h]
    rfl

/-- A saved finite dictionary for indices fixed by the formula and depth.
The association list is made before the key is supplied. -/
def replyMemory [Fintype I] (f : I → B) : I → B :=
  Quot.liftOn (univ : Finset I).val
    (fun l : List I =>
      let data := l.map (fun i => (i,f i))
      fun key => assocGet key f data)
    (by intro l r _; funext key; exact (mapped_get key f l).trans (mapped_get key f r).symm)

theorem reply_memory [Fintype I] (f : I → B) : replyMemory f = f := by
  unfold replyMemory
  generalize (univ : Finset I).val = m
  induction m using Quot.inductionOn with
  | h l => exact funext fun i => mapped_get i f l

def directVector {n : ℕ} (f : Fin n → B) : Fin n → B :=
  let v := Vector.ofFn f
  fun i => v.get i

theorem direct_vector {n : ℕ} (f : Fin n → B) : directVector f = f :=
  funext (vector_read f)

end SparseFO
