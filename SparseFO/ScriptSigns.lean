module
public import SparseFO.ScriptNear

@[expose] public section
open Function Finset
namespace SparseFO
variable {P I : Type} {q z : ℕ} {U V : Finset ℕ}

def activeTree (t : TypedLeaf P q (insert z U)) (h : z ∈ t.vars) :
    TestScript (ColumnScript P q) q t.vars t.body := by
  rcases t with ⟨w,sub,f,a⟩
  change z ∈ w at h
  cases a with
  | test _ b _ => exact b
  | bit => exact (notMem_empty _ h).elim

def inactiveTree (t : TypedLeaf P q (insert z U)) (h : z ∉ t.vars) :
    LocalScript (q+1) U (Full t.body) := by
  rcases t with ⟨w,sub,f,a⟩
  change z ∉ w at h
  cases a with
  | test n b g =>
    have small : w ⊆ U := fun _ y => (mem_insert.mp (sub y)).resolve_left fun e => h (e ▸ y)
    exact scriptAtom small n (widenScript (fun _ => liftColumn) b (Nat.le_succ _))
      (local_raise g (Nat.le_succ _))
  | bit b => exact scriptBit (liftColumn b)

variable [Fintype I] [DecidableEq I] (T : I → TypedLeaf P q (insert z U)) (v : I → Bool)

def signVector (v : I → Bool) := fun i => v i = true

def activeScript :
    ActiveScript (ScanActiveFamily (fun i => forgetLeaf (T i)) (signVector v)) := by
  intro W _
  change TestScript (ColumnScript P q) q (insert z W)
    (ScanSignedActive (fun i => forgetLeaf (T i)) (signVector v) W)
  unfold ScanSignedActive
  apply TestScript.all
  intro i
  simp only [forgetLeaf,signVector]
  by_cases h : z ∈ (T i).vars
  · simp only [h,true_implies]
    apply signScript
    by_cases sub : (T i).vars ⊆ insert z W
    · simp only [sub,true_and]
      exact .enlarge sub (activeTree _ h)
    simp only [sub,false_and]
    exact constantScript _ _
  simp only [h,false_implies]
  exact constantScript _ _

def inactiveScript :
    LocalScript (q+1) U (ScanUnchangedBits (fun i => forgetLeaf (T i)) (signVector v)) := by
  unfold ScanUnchangedBits
  apply scriptAll
  intro i
  simp only [forgetLeaf,signVector]
  by_cases h : z ∈ (T i).vars
  · simp only [h,not_true_eq_false,false_implies]
    exact scriptConst _
  simp only [h,not_false_eq_true,true_implies]
  exact scriptSign (inactiveTree _ h) _

end SparseFO
