module
public import SparseFO.TapeEvaluation
public import SparseFO.GraphPass

@[expose] public section
open Function Finset
namespace SparseFO
variable {n m : ℕ} {S : Finset (Fin n)} {v : Vector Bool n}

inductive MaskOp where
  | all
  | read (i : ℕ)
  | inter (p q : MaskOp)
  | unite (p q : MaskOp)
  | minus (p q : MaskOp)

def MaskOp.eval (n : ℕ) (d : BitStore) : MaskOp → Vector Bool n
  | .all => Vector.ofFn fun _ => true
  | .read i => Vector.ofFn fun x => readStore d i x.val
  | .inter p q =>
    let a := p.eval n d
    let b := q.eval n d
    Vector.ofFn fun i => a.get i && b.get i
  | .unite p q =>
    let a := p.eval n d
    let b := q.eval n d
    Vector.ofFn fun i => a.get i || b.get i
  | .minus p q =>
    let a := p.eval n d
    let b := q.eval n d
    Vector.ofFn fun i => a.get i && !b.get i

def MaskOp.steps (n : ℕ) : MaskOp → ℕ
  | .all => n+1
  | .read _ => 2*n+1
  | .inter p q | .unite p q | .minus p q => 4*n+1+p.steps n+q.steps n

def MaskOp.nodes : MaskOp → ℕ
  | .all | .read _ => 1
  | .inter p q | .unite p q | .minus p q => 1+p.nodes+q.nodes

def MaskOp.sets (n : ℕ) (s : ℕ → Finset (Fin n)) : MaskOp → Finset (Fin n)
  | .all => univ
  | .read i => s i
  | .inter p q => p.sets n s ∩ q.sets n s
  | .unite p q => p.sets n s ∪ q.sets n s
  | .minus p q => p.sets n s \ q.sets n s

def ShowsSet (v : Vector Bool n) (S : Finset (Fin n)) := ∀ i, v.get i = true ↔ i ∈ S

theorem mask_value (s : ℕ → Finset (Fin n)) (d : BitStore)
    (h : ∀ i (j : Fin n), readStore d i j.val = true ↔ j ∈ s i) (p : MaskOp) :
    ShowsSet (p.eval n d) (p.sets n s) := by
  intro i
  induction p <;> simp_all [MaskOp.eval,MaskOp.sets,vector_read,Bool.eq_false_iff]

theorem mask_steps (p : MaskOp) : p.steps n ≤ (4*n+1)*p.nodes := by
  induction p <;> simp only [MaskOp.steps,MaskOp.nodes,mul_add,mul_one] <;> omega

end SparseFO
