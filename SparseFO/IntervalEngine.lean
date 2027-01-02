module
public import SparseFO.CopyProgram

@[expose] public section
open Function Finset
namespace SparseFO
variable {n : ℕ}

/-- Static instructions for a marked sentence and its input cells. -/
structure WindowCode (n : ℕ) where
  paint : CopyProgram
  check : ReadyTape n

def WindowCode.eval (c : WindowCode n) (p : BitStore) (l u : ℕ) :=
  rowRead (executeTape c.check (paintProgram p l u c.paint)) 0

def WindowCode.steps (c : WindowCode n) (l u : ℕ) :=
  paintSteps l u c.paint + 16*(tapeQuery c.check+2)

inductive Descent where
  | single
  | split (half : ℕ) (child : Descent)

/-- Visit the right subtree first, prepending hits to an accumulator.
The two children share the same code, also at an empty interval. -/
def Descent.eval (c : WindowCode n) (p : BitStore) : Descent → ℕ → List ℕ → List ℕ
  | .single,l,s => if c.eval p l (l+1) then l::s else s
  | .split a q,l,s =>
    if c.eval p l (l+2*a) then q.eval c p l (q.eval c p (l+a) s) else s

def Descent.steps (c : WindowCode n) (p : BitStore) : Descent → ℕ → ℕ
  | .single,l => 8 + c.steps l (l+1)
  | .split a q,l => 8 + c.steps l (l+2*a) +
      if c.eval p l (l+2*a) then q.steps c p (l+a)+q.steps c p l else 0

def descentCode : ℕ → Descent
  | 0 => .single
  | h+1 => .split (2^h) (descentCode h)

theorem descent_eval (c : WindowCode n) (p : BitStore) (h l : ℕ) (s : List ℕ) :
    (descentCode h).eval c p l s = (probeTree (c.eval p) h l).1 ++ s := by
  induction h generalizing l s with
  | zero =>
    rw [descentCode,Descent.eval,probeTree]
    split <;> rfl
  | succ h ih =>
    rw [descentCode,Descent.eval,probeTree,pow_succ']
    split
    · simp only [ih,List.append_assoc]
    rfl

theorem descent_steps (c : WindowCode n) (p : BitStore) (h l : ℕ) (b : ℕ)
    (cap : ∀ i j, 8+c.steps i j ≤ b) :
    (descentCode h).steps c p l ≤ (probeTree (c.eval p) h l).2*b := by
  induction h generalizing l with
  | zero =>
    rw [descentCode,Descent.steps,probeTree,one_mul]
    exact cap _ _
  | succ h ih =>
    rw [descentCode,Descent.steps,probeTree,pow_succ']
    split
    · simp only [add_mul,one_mul]
      have := cap l (l+2*2^h)
      have := ih l
      have := ih (l+2^h)
      omega
    simp only [add_zero,one_mul]
    exact cap _ _

end SparseFO
