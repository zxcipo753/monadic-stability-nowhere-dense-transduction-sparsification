module
public import SparseFO.CompileLocal

@[expose] public section
open Function Finset
namespace SparseFO
variable {P J : Type} {f : J → Ink P} {F : GTest P} {Q k i l h : ℕ}

def compileReply (child : LocalEngine Q l h) (b : TestScript (ColumnRef f) Q {i} F)
    (z : Option (Fin k)) (r : ReplyBits J k Q) :=
  compileTest child (childRequest b z r).tree

def emitReplies (child : LocalEngine Q l h) (b : TestScript (ColumnRef f) Q {i} F)
    (k : ℕ) : ReplyRecipes Q l k J :=
  fun z r => (compileReply child b z r).program

theorem emit_replies [Fintype J] (child : LocalEngine Q l h)
    (b : TestScript (ColumnRef f) Q {i} F) (k : ℕ) :
    ∃ c, BankMakes (scriptedBank b k) (emitReplies child b k) c h := by
  classical
  choose c u using fun (z : Option (Fin k)) (r : ReplyBits J k Q) =>
    (compileReply child b z r).bound
  refine ⟨∑ z, ∑ r, c z r,fun a => ⟨fun z r => (u z r a).1,?_⟩⟩
  rw [bankWork,sum_mul]
  apply sum_le_sum; intro z _
  rw [sum_mul]
  exact sum_le_sum fun r _ => (u z r a).2

def compileFork [Fintype J] [DecidableEq J] (child : LocalEngine Q (l+1) h)
    (b : TestScript (ColumnRef f) Q {i} F)
    (old : ∀ j, CertifiedColumn Q l (h+1) true (f j)) (loc : LocalAt Q {i} F) :
    CertifiedColumn Q l (h+1) true (fun G x => Full F G (fun _ => x)) := by
  let src := fun j => (old j).program
  let r := emitReplies child b (dropSlots Q l)
  refine ⟨.split src r,?_⟩
  classical
  let A := scriptedBank b (dropSlots Q l)
  obtain ⟨c,ch⟩ := emit_replies child b (dropSlots Q l)
  choose d bound using fun j => (old j).bound
  let rate := forkRate J (dropSlots Q l) Q d c
  refine ⟨rate+1,?_⟩
  rintro ⟨n,E,s,S,H,depth,W,t⟩
  cases t with
  | empty =>
    obtain ⟨fit,e⟩ := vacant_rows n Q P
    dsimp only [buildOn]
    rw [buildScan,dite_eq_right Finset.not_nonempty_empty]
    exact ⟨⟨fit,fun _ _ _ x m => (notMem_empty x (m rfl)).elim⟩,
      by rw [card_empty]; exact e.trans (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))⟩
  | fork H m L p order pick V t =>
    obtain ⟨ok,e⟩ := plan_fork loc H m L p order pick V t depth A bound ch
    exact ⟨ok,e.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩

def advanceEngine (child : LocalEngine Q (l+1) h) : LocalEngine Q l (h+1) :=
  fun _ _ _ t loc =>
    let a := collectScript t
    letI := a.finite
    letI := a.comparison
    compileFork child a.row a.source loc

def terminalEngine (Q l : ℕ) : LocalEngine Q l 0 := by
  intro P i F _ _
  refine ⟨.combine (I := Empty) Empty.elim (fun _ => false),1,fun b => ?_⟩
  have e := rank_zero b.simple b.path b.depth
  rw [buildOn,buildScan]
  refine ⟨⟨.combine _ (fun j => j.elim),?_⟩,by simp [arrayWork,card_eq_zero.mpr e]⟩
  intro _ _ _ x g
  have m := g rfl; rw [e] at m; exact (notMem_empty _ m).elim

def depthEngine (Q : ℕ) : (l h : ℕ) → LocalEngine Q l h
  | l,0 => terminalEngine Q l
  | l,h+1 => advanceEngine (depthEngine Q (l+1) h)

def generateRecipes {u : Bool} (t : TestScript ColorSource Q (AtSlot u i) F) :
    Recipes Q P :=
  fun d => (compileTest (depthEngine Q 0 d) t).program

end SparseFO
