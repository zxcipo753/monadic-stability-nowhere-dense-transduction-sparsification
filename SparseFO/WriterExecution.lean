module
public import SparseFO.FiniteExecution

@[expose] public section
open Function Finset
namespace SparseFO

def writerStep (s : PrintState) : List Bool ⊕ PrintState :=
  match s.1 with
  | [] => .inl s.2
  | _::_ => .inr (printStep s)

variable {l : List Bool} {t : List PendingWord} {k : ℕ} {out : List Bool}

theorem extend_bits (i : ℕ)
    (h : ReachesOutput writerStep (t,tallyBits i ++ l) k out) :
    ReachesOutput writerStep (.ones i :: t,l) (i+1+k) out := by
  induction i generalizing l with
  | zero =>
    rw [Nat.add_comm]
    exact .next rfl h
  | succ i ih =>
    rw [Nat.succ_add]
    refine .next (u := (.ones i::t,true::l)) rfl ?_
    apply ih
    simpa [tallyBits,List.replicate_succ'] using h

theorem extend_field (i : ℕ)
    (h : ReachesOutput writerStep (t,fieldWord i ++ l) k out) :
    ReachesOutput writerStep (.field i :: t,l) (i+2+k) out := by
  rw [Nat.succ_add]
  rw [fieldWord,List.append_assoc] at h
  exact .next rfl (extend_bits i (l := false :: l) h)

theorem extend_print (p : Prog)
    (h : ReachesOutput writerStep (t,p.bits ++ l) k out) :
    ReachesOutput writerStep (.visit p :: t,l) (printLength p+k) out := by
  induction p generalizing t l k with
  | lit i =>
    rw [printLength,Nat.succ_add]
    exact .next rfl (extend_field (14+2*i) (l := l) h)
  | arg i =>
    rw [printLength,Nat.succ_add]
    exact .next rfl (extend_field (15+2*i) (l := l) h)
  | size =>
    rw [printLength,Nat.succ_add]
    exact .next rfl (extend_field 0 (l := l) h)
  | op b p q a c =>
    rw [printLength,Nat.succ_add,add_assoc,add_assoc]
    simp only [Prog.bits,List.append_assoc] at h
    exact .next rfl (extend_field (opNumber b) (l := l) (c (a h)))
  | collect p q a c =>
    rw [printLength,Nat.succ_add,add_assoc,add_assoc]
    simp only [Prog.bits,List.append_assoc] at h
    exact .next rfl (extend_field 1 (l := l) (c (a h)))
  | branch a p q i j v =>
    rw [printLength,Nat.succ_add,add_assoc,add_assoc,add_assoc]
    simp only [Prog.bits,List.append_assoc] at h
    exact .next rfl (extend_field 13 (l := l) (v (j (i h))))

theorem writer_execution (p : Prog) :
    ReachesOutput writerStep ([.visit p],[]) (printLength p+1) p.bits :=
  extend_print p (by rw [List.append_nil]; exact .last rfl)

def assembleFile (p : Prog) : List Bool :=
  runUntil writerStep ([.visit p],[]) ⟨_,_,writer_execution p⟩

theorem assemble_file (p : Prog) : assembleFile p = p.bits :=
  run_until _ (writer_execution p)

end SparseFO
