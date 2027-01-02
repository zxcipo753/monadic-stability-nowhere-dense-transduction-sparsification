module
public import SparseFO.RowStorage

@[expose] public section
open Function Finset
namespace SparseFO
noncomputable section
variable {n k Q : ℕ} {P J : Type}

/-- Materialize source arrays, then the selected reply branch for each
block and each removed argument. Read a broadcast answer at the spare
position when the argument is outside the residual domain. -/
def columnRun (x₀ : Fin n) : {P : Type} → MarkProgram n Q P → Finset (Fin n) →
    MarkInput n P → Fin n → Bool
  | _,.read j,S,a => storeColumn x₀ S (a j)
  | _,@MarkProgram.combine _ _ _ _ _ p f,S,a =>
    let src := storedArray fun i => columnRun x₀ (p i) S a
    storeColumn x₀ S (fun x => f (fun i => src i x))
  | _,.any A p,S,a =>
    let src := columnRun x₀ p A a
    let bit := decide (∃ x ∈ A, src x = true)
    storeColumn x₀ S (fun _ => bit)
  | _,.around A near p,S,a =>
    let src := columnRun x₀ p A a
    let ball := selectColumn A src near
    storeColumn x₀ S ball
  | _,@MarkProgram.split _ _ _ _ _ _ _ _ D route which p sub,S,a =>
    let src := storedArray fun j => columnRun x₀ (p j) S a
    let cells := storedArray fun i =>
      let r := storedArray fun j => storedArray (replyBits (Q := Q) (D i) src j)
      let input := frozenBits (Q := Q) (D i) src
      storedArray fun z => columnRun x₀ (sub i z r) (D i).child input
    storeColumn x₀ S (fun x => cells (route x) (which x) x)

def inputEq (S : Finset (Fin n)) (a b : MarkInput n P) := ∀ j x, x ∈ S → a j x = b j x

theorem frozen_eq {S : Finset (Fin n)} {a b : MarkInput n J} (t : inputEq S a b)
    (D : BlockData n k) (x) (m : x ∈ S) (j : Frozen J k Q) :
    frozenBits D a j x = frozenBits D b j x := by
  cases j with
  | old u => exact t u x m
  | member | same | neighbor | ball => rfl

theorem stored_replies [Fintype J] {S : Finset (Fin n)} {a b : MarkInput n J} (t : inputEq S a b)
    (D : BlockData n k) (inside : ∀ z, D.gone z ∈ S) :
    storedArray (fun j => storedArray (replyBits (Q := Q) D a j)) = replyBits D b := by
  funext j z
  rw [stored_array,stored_array]
  exact frozen_eq t _ _ (inside _) _

theorem select_equal {S : Finset (Fin n)} {a b : Fin n → Bool} (t : sameColumn S true a b)
    (near : Fin n → Fin n → Bool) : selectColumn S a near = selectColumn S b near := by
  have e : (S.filter fun x => a x) = (S.filter fun x => b x) := by
    ext x
    rw [mem_filter,mem_filter]
    exact and_congr_right fun m => by rw [t x (fun _ => m)]
  unfold selectColumn
  simp only [e]

end
end SparseFO
