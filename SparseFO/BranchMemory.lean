module
public import SparseFO.RankMemory

@[expose] public section
open Function Finset
namespace SparseFO
variable {n Q k m : ℕ} {J P : Type}

def frozenCompare [DecidableEq J] : DecidableEq (Frozen J k Q) := by
  intro x y
  cases x <;> cases y <;> simp <;> infer_instance

def branchMemory [Fintype J] [DecidableEq J] (D : Fin m → FrozenRows n Q k J)
    (route : Fin n → Fin m) (which : Fin n → Option (Fin k))
    (src : J → Runner n P)
    (sub : Fin m → Option (Fin k) → ReplyBits J k Q → Runner n (Frozen J k Q)) :
    Runner n P :=
  letI : DecidableEq (Frozen J k Q) := frozenCompare
  let pins := directVector D
  let top := replyMemory src
  let way := directVector route
  let out := directVector which
  let bank := directVector fun i => replyMemory fun z => replyMemory (sub i z)
  fun a =>
    let u := replyMemory fun j => top j a
    let cells := directVector fun i =>
      let f := pinInput (pins i) u
      let r := replyMemory fun j => directVector fun z => f j ((pins i).gone z)
      replyMemory fun z => bank i z r f
    fun x => cells (way x) (out x) x

theorem branch_memory [Fintype J] [DecidableEq J] (D : Fin m → BlockData n k)
    (route : Fin n → Fin m) (which : Fin n → Option (Fin k))
    (src : J → Runner n P)
    (sub : Fin m → Option (Fin k) → ReplyBits J k Q → Runner n (Frozen J k Q))
    (a : MarkInput n P) :
    branchMemory (fun i => pinAddresses (D i)) route which src sub a =
      let u := fun j => src j a
      fun x => sub (route x) (which x) (replyBits (D (route x)) u)
        (frozenBits (D (route x)) u) x := by
  simp only [branchMemory,direct_vector,reply_memory,pin_addresses]
  simp only [pinAddresses,direct_vector]
  rfl

end SparseFO
