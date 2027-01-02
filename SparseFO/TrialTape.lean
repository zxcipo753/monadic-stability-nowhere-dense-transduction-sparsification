module
public import SparseFO.ImageCompiler

@[expose] public section
open Function Finset
namespace SparseFO

/-- Each record is a pair of delimited instruction strings. Read the
guard, then either run the result file or skip it and advance. -/
inductive TrialTape where
  | stop
  | test (guard answer : List Bool) (rest : TrialTape)

def frameBytes (p : List Bool) := fieldWord p.length ++ p

def peelFrame : List Bool → ℕ → List Bool × List Bool
  | [],_ => ([],[])
  | true::l,k => peelFrame l (k+1)
  | false::l,k => (l.take k,l.drop k)

theorem peel_frame (p t : List Bool) : peelFrame (frameBytes p ++ t) 0 = (p,t) := by
  have h (k i : ℕ) : peelFrame (fieldWord k ++ (p ++ t)) i =
      ((p ++ t).take (i+k),(p ++ t).drop (i+k)) := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [show fieldWord (k+1) ++ (p ++ t) = true::(fieldWord k ++ (p ++ t)) by
        simp [fieldWord,tallyBits,List.replicate_succ],peelFrame,ih,show i+1+k=i+(k+1) by omega]
  rw [frameBytes,List.append_assoc,h,Nat.zero_add,List.take_left,List.drop_left]

def TrialTape.bytes : TrialTape → List Bool
  | .stop => []
  | .test g a t => frameBytes g ++ (frameBytes a ++ t.bytes)

def readTrial (l : List Bool) :=
  let z := peelFrame l 0
  let a := peelFrame z.2 0
  (z.1,a.1,a.2)

theorem read_trial (g a : List Bool) (p : TrialTape) :
    readTrial (TrialTape.bytes (.test g a p)) = (g,a,p.bytes) := by
  simp only [TrialTape.bytes,readTrial,peel_frame]

def TrialTape.eval (m : ℕ) (d : BitFiles) : TrialTape → List Bool
  | .stop => []
  | .test g a p => if testHead (imageValue m d g) then imageValue m d a else p.eval m d

def frameTicks (g a : List Bool) :=
  1+doubleSweep ((frameBytes g).length+(frameBytes a).length)

def TrialTape.steps (m : ℕ) (d : BitFiles) : TrialTape → ℕ
  | .stop => 1
  | .test g a p => frameTicks g a + fileTime m d g +
      (if testHead (imageValue m d g) then fileTime m d a else p.steps m d)

def TrialTape.plan (s : LoopBound) : TrialTape → LoopBound
  | .stop => .fixed 1
  | .test g a p =>
    ((LoopBound.fixed (frameTicks g a)).plus (fileLimit s g)).plus
      ((fileLimit s a).plus (p.plan s))

theorem trials_plan {m : ℕ} {d : BitFiles} {s : LoopBound} (u : inputCells d ≤ s.atSize m)
    (p : TrialTape) : p.steps m d ≤ (p.plan s).atSize m := by
  induction p with
  | stop => exact loops_fixed _ _
  | test g a p ih =>
    rw [TrialTape.steps,TrialTape.plan]
    apply loops_plus (loops_plus (loops_fixed _ _) (file_time u g))
    split
    · exact (Nat.le_add_right _ _).trans (loops_plus (file_time u a) ih)
    exact (Nat.le_add_left _ _).trans (loops_plus (file_time u a) ih)

def inspectTrials (m : ℕ) (d : BitFiles) : ℕ → List Bool → List Bool
  | 0,_ => []
  | k+1,l =>
    let z := readTrial l
    if testHead (imageValue m d z.1) then imageValue m d z.2.1 else inspectTrials m d k z.2.2

def inspectTicks (m : ℕ) (d : BitFiles) : ℕ → List Bool → ℕ
  | 0,_ => 1
  | k+1,l =>
    let z := readTrial l
    frameTicks z.1 z.2.1 + fileTime m d z.1 +
      (if testHead (imageValue m d z.1) then fileTime m d z.2.1 else inspectTicks m d k z.2.2)

end SparseFO
