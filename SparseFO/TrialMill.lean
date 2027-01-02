module
public import SparseFO.ForgeTrace
public import SparseFO.ForgePage

@[expose] public section
open Function Finset
namespace SparseFO


/-- A trial uses either the two small marker trees, or a parser whose
result selects a test and a graph writer. The index is the only input. -/
inductive MillCase where
  | emit (p q : Forge)
  | parse {A : Type 1} (g : RecordFeed A) (k : A → Forge × Forge)

structure TrialMill where
  zero : MillCase
  next : ℕ → MillCase

def TrialMill.start (m : TrialMill) : ℕ → MillCase
  | 0 => m.zero
  | j+1 => m.next j

def MillCase.pair : MillCase → Prog × Prog
  | .emit p q => (p.tree,q.tree)
  | .parse g k => let z := k g.value; (z.1.tree,z.2.tree)

def MillCase.moves : MillCase → ℕ
  | .emit p q => 2+p.moves+q.moves
  | .parse g k => let z := k g.value; 3+g.ticks+z.1.moves+z.2.moves

def TrialMill.pair (m : TrialMill) (i : ℕ) := (m.start i).pair
def TrialMill.moves (m : TrialMill) (i : ℕ) := (m.start i).moves

inductive TrialRun : MillCase → ℕ → Prog × Prog → Prop where
  | emit {p q u v x y} : ForgeTrace p u x → ForgeTrace q v y →
      TrialRun (.emit p q) (2+u+v) (x,y)
  | parse {A} {g : RecordFeed A} {k : A → Forge × Forge} {z t u v x y} :
      RecordTrace g t z → ForgeTrace (k z).1 u x → ForgeTrace (k z).2 v y →
      TrialRun (.parse g k) (3+t+u+v) (x,y)

theorem trial_run (m : TrialMill) (i : ℕ) :
    TrialRun (m.start i) (m.moves i) (m.pair i) := by
  unfold TrialMill.moves TrialMill.pair
  cases m.start i with
  | emit p q => exact .emit (forge_trace p) (forge_trace q)
  | parse g k => exact .parse (record_trace g) (forge_trace (k g.value).1) (forge_trace (k g.value).2)

theorem record_deterministic {A} {p : RecordFeed A} {t x} (h : RecordTrace p t x) :
    p.ticks = t ∧ p.value = x := by
  induction h with
  | store => exact ⟨rfl,rfl⟩
  | low h _ b =>
    obtain ⟨u,v⟩ := feed_deterministic h
    rw [RecordFeed.ticks,RecordFeed.value,u,v,b.1,b.2]
    exact ⟨rfl,rfl⟩
  | take _ _ a b =>
    rw [RecordFeed.ticks,RecordFeed.value,a.1,a.2,b.1,b.2]
    exact ⟨rfl,rfl⟩
  | family _ ih =>
    rw [RecordFeed.ticks,RecordFeed.value]
    exact ⟨congrArg (1+·) (Finset.sum_congr rfl fun i _ => congrArg (1+·) (ih i).1),
      funext fun i => (ih i).2⟩

theorem trial_deterministic {p t x} (h : TrialRun p t x) : p.moves = t ∧ p.pair = x := by
  cases h with
  | emit a b =>
    obtain ⟨u,v⟩ := forge_deterministic a
    obtain ⟨w,z⟩ := forge_deterministic b
    rw [MillCase.moves,MillCase.pair,u,v,w,z]
    exact ⟨rfl,rfl⟩
  | parse g a b =>
    obtain ⟨s,r⟩ := record_deterministic g
    obtain ⟨u,v⟩ := forge_deterministic a
    obtain ⟨w,z⟩ := forge_deterministic b
    simp only [MillCase.moves,MillCase.pair,s,r,u,v,w,z,true_and]

end SparseFO
