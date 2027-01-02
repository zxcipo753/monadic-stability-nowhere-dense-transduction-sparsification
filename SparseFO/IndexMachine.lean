module
public import SparseFO.OnDemand

@[expose] public section
open Function Finset
namespace SparseFO

/-- Counter instructions and a second stack for building trees. A jump
to an absent instruction, an empty stack or an unknown register loops.
There is no instruction that calls a mathematical function of the index. -/
inductive BuildOp where
  | add (r : ℕ)
  | take (r target : ℕ)
  | go (j : ℕ)
  | literal (r : ℕ)
  | argument (r : ℕ)
  | size
  | binary (b : WordOp)
  | branch
  | collect
  | send

structure IndexMachine where
  code : Array BuildOp
  scratch : ℕ

structure BuildState where
  pc : ℕ
  registers : Array ℕ
  trees : List Prog

def startBuild (M : IndexMachine) (i : ℕ) : BuildState :=
  ⟨0,#[i] ++ Array.replicate M.scratch 0,[]⟩

def buildStep (M : IndexMachine) (s : BuildState) : (Prog × Prog) ⊕ BuildState :=
  let reg := s.registers
  let st := s.trees
  let j := s.pc+1
  let advance := fun x => Sum.inr (α := Prog × Prog) (BuildState.mk j reg x)
  match M.code[s.pc]? with
  | some (.add r) =>
    if h : r < reg.size then .inr ⟨j,reg.set r (reg[r]+1),st⟩ else .inr s
  | some (.take r z) =>
    if h : r < reg.size then
      if reg[r] = 0 then .inr ⟨z,reg,st⟩ else .inr ⟨j,reg.set r (reg[r]-1),st⟩
    else .inr s
  | some (.go b) => .inr ⟨b,reg,st⟩
  | some (.literal r) => if h : r < reg.size then advance (.lit reg[r]::st) else .inr s
  | some (.argument r) => if h : r < reg.size then advance (.arg reg[r]::st) else .inr s
  | some .size => advance (.size::st)
  | some (.binary b) =>
    match st with
    | q::p::l => advance (.op b p q::l)
    | _ => .inr s
  | some .branch =>
    match st with
    | q::p::a::l => advance (.branch a p q::l)
    | _ => .inr s
  | some .collect =>
    match st with
    | q::p::l => advance (.collect p q::l)
    | _ => .inr s
  | some .send =>
    match st with
    | q::p::_ => .inl (p,q)
    | _ => .inr s
  | none => .inr s

def Generates (M : IndexMachine) (src : TrialSource) :=
  ∀ i, ∃ t, ReachesOutput (buildStep M) (startBuild M i) t (src i)

variable {M : IndexMachine} {src : TrialSource}

theorem build_stops (e : Generates M src) (i : ℕ) : StopsAt (buildStep M) (startBuild M i) := by
  obtain ⟨t,h⟩ := e i
  exact ⟨t,_,h⟩

def generatedBy (e : Generates M src) (i : ℕ) :=
  runUntil (buildStep M) (startBuild M i) (build_stops e i)

def movesBy (e : Generates M src) (i : ℕ) :=
  (timeRun (buildStep M) (startBuild M i) (build_stops e i)).1

theorem generated_by (e : Generates M src) : generatedBy e = src := by
  funext i
  obtain ⟨_,h⟩ := e i
  exact run_until _ h

theorem measured_build (e : Generates M src) (i : ℕ) :
    ReachesOutput (buildStep M) (startBuild M i) (movesBy e i) (generatedBy e i) := by
  obtain ⟨_,h⟩ := e i
  rw [movesBy,time_run _ h,generated_by]
  exact h

end SparseFO
