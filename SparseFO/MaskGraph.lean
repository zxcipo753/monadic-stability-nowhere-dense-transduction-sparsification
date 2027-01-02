module
public import SparseFO.MaskDirectory

@[expose] public section
open Function Finset
namespace SparseFO
variable {n m : ℕ} {S : Finset (Fin n)} {v : Vector Bool n}

def ShowsGraph (g : BitStore) (E : Fin n → Fin n → Prop) :=
  ∀ i j : Fin n, readStore g i.val j.val = true ↔ E i j

def lookupArc (g : BitStore) (a : Array (Fin n)) (i j : ℕ) : Bool :=
  match a[i]?,a[j]? with
  | some x,some y => readStore g x.val y.val
  | _,_ => false

abbrev InLists (m : ℕ) := Vector (List (Fin m)) m

def makeLists (g : BitStore) (a : Array (Fin n)) (m : ℕ) : InLists m :=
  Vector.ofFn fun j => (List.finRange m).filter fun i => lookupArc g a i.val j.val

variable {g : BitStore} {E : Fin n → Fin n → Prop}

theorem mask_lists (e : ShowsGraph g E) (h : ShowsSet v S) :
    (makeLists g (forwardNames v) S.card).get = rankLists E S := by
  classical
  funext j
  rw [makeLists,vector_read,rankLists]
  congr 1
  funext i
  rw [lookupArc,forward_names h,forward_names h]
  exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact e _ _)

/-- A pass reads only the preceding vector and the incoming arrays.
A new path adds one cell pointing to its predecessor list. -/
inductive PathOp where
  | initial
  | advance (p : PathOp)

def PathOp.eval (A : InLists m) (x : Fin m) : PathOp → PathRow m
  | .initial => Vector.ofFn fun y => if x = y then some [x] else none
  | .advance p =>
    let v := p.eval A x
    Vector.ofFn fun y =>
      match v.get y with
      | some w => some w
      | none =>
        match (A.get y).find? (fun z => (v.get z).isSome) with
        | none => none
        | some z => (v.get z).map (y :: ·)

def PathOp.steps (A : InLists m) : PathOp → ℕ
  | .initial => ∑ _ : Fin m, 1
  | .advance p => p.steps A + ∑ y : Fin m, (2+(A.get y).length)

def waves : ℕ → PathOp
  | 0 => .initial
  | r+1 => .advance (waves r)

theorem waves_value (A : InLists m) (x : Fin m) (r : ℕ) :
    (waves r).eval A x = pathRow A.get x r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [waves,PathOp.eval,ih,pathRow]; rfl

theorem waves_steps (A : InLists m) (r : ℕ) :
    (waves r).steps A = rowAccess A.get r := by
  induction r with
  | zero => simp [waves,PathOp.steps,rowAccess]
  | succ r ih =>
    rw [waves,PathOp.steps,ih,sum_add_distrib]
    simp only [rowAccess,allEntries,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    ring

end SparseFO
