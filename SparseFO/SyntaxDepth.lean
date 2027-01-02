module
public import SparseFO.SyntaxFrozen
public import SparseFO.GraphScript
public import SparseFO.FiniteNumberings

@[expose] public section
open Function Finset
namespace SparseFO


variable {P J : Type} {q k Q l h i : ℕ} {U : Finset ℕ} {F : GTest P} {f : J → Ink P}

def childProgram (s : LocalEngine Q l h) (jobs : LocalJobs s) (r : ReplyBits J k Q)
    (z : Option (Fin k))
    (c : ChildScript f r Q (AtSlot z.isNone i)
      (fun B a => F B.G B.part (restored B (fun _ => z) a))) :
    FormJob (compileTest s c.tree).program :=
  (testJob s jobs c.tree).map CertifiedColumn.program

def formReplies [Fintype J] [DecidableEq J] (s : LocalEngine Q l h) (jobs : LocalJobs s)
    (t : TestScript (ColumnRef f) Q {i} F) (k : ℕ) : FormJob (emitReplies s t k) := by
  let _ : DecidableEq (Frozen J k Q) := sameFrozen
  apply FormJob.table
  intro z
  apply FormJob.table
  intro r
  exact FormJob.call (fun c => (compileTest s c.tree).program)
    (requestJob t z r) (childProgram (F := F) s jobs r z)

def formFork [Fintype J] [DecidableEq J] (s : LocalEngine Q (l+1) h) (jobs : LocalJobs s)
    (t : TestScript (ColumnRef f) Q {i} F)
    (old : ∀ j, CertifiedColumn Q l (h+1) true (f j)) (loc : LocalAt Q {i} F) :
    FormJob (compileFork s t old loc) := by
  let a := FormJob.table (v := fun j => (old j).program)
    (fun j => .record (old j).program)
  let r := a.pair (formReplies s jobs t (dropSlots Q l)) (@ScanRecipe.split Q l P J _ _)
  exact FormJob.pack (B := CertifiedColumn Q l (h+1) true (fun G x => Full F G (fun _ => x))) r fun y eq => ⟨y,by rw [eq]; exact (compileFork s t old loc).bound⟩

def collectionJob (s : LocalEngine Q (l+1) h) (jobs : LocalJobs s)
    (loc : LocalAt Q {i} F)
    (a : CollectedScript (CertifiedColumn Q l (h+1) true) Q {i} F) :
    letI := a.finite
    letI := a.comparison
    FormJob (compileFork s a.row a.source loc) := by
  letI := a.finite
  letI := a.comparison
  exact formFork s jobs a.row a.source loc

def advanceJob (s : LocalEngine Q (l+1) h) (jobs : LocalJobs s) : LocalJobs (advanceEngine s) :=
  fun _ i F t loc => FormJob.call
    (fun a : CollectedScript (CertifiedColumn Q l (h+1) true) Q {i} F =>
      letI := a.finite
      letI := a.comparison
      compileFork s a.row a.source loc)
    (collectJob t) (collectionJob s jobs loc)

def engineJob (Q : ℕ) : (l h : ℕ) → LocalJobs (depthEngine Q l h)
  | _,0 => fun _ _ _ _ _ => .record _
  | l,h+1 => advanceJob (depthEngine Q (l+1) h) (engineJob Q (l+1) h)

def questionJob (p : GraphQuestion P k) (d : ℕ) :
    FormJob ((emitQuestion p).2 d) :=
  (testJob (depthEngine (topScript p).depth 0 d) (engineJob _ _ d)
    (u := true) (i := 0) (topScript p).tree).map CertifiedColumn.program

theorem question_job (p : GraphQuestion P k) (d : ℕ) :
    (questionJob p d).exec.val = (emitQuestion p).2 d ∧ 1 ≤ (questionJob p d).steps :=
  ⟨form_value _,form_steps _⟩

end SparseFO
