module
public import SparseFO.WordLoader
public import SparseFO.BitForks

@[expose] public section
open Function Finset
namespace SparseFO
variable {m k : ℕ} {d : BitFiles} {v : List ℕ}

theorem unary_first {a b : ℕ} {l r : List Bool}
    (h : fieldWord a ++ l = fieldWord b ++ r) : a = b ∧ l = r := by
  induction a generalizing b with
  | zero => cases b <;> simp [fieldWord,tallyBits,List.replicate_succ] at h ⊢; exact h
  | succ a ih =>
    cases b with
    | zero => simp [fieldWord,tallyBits,List.replicate_succ] at h
    | succ b =>
      have t : fieldWord a ++ l = fieldWord b ++ r := by
        simpa only [fieldWord,tallyBits,List.replicate_succ,List.cons_append,
          List.cons.injEq,true_and] using h
      exact ⟨congrArg Nat.succ (ih t).1,(ih t).2⟩

def tupleWord (x : Fin k → Fin m) :=
  (List.finRange k).flatMap fun i => fieldWord (x i).val

theorem tuple_word_inj : Injective (tupleWord (m := m) (k := k)) := by
  intro x y h
  have aux (l : List (Fin k)) (e : (l.flatMap fun i => fieldWord (x i).val) =
      (l.flatMap fun i => fieldWord (y i).val)) (j) (m : j ∈ l) : x j = y j := by
    induction l with
    | nil => simp at m
    | cons i l ih =>
      rw [List.flatMap_cons,List.flatMap_cons] at e
      rcases List.mem_cons.mp m with rfl|u
      · exact Fin.ext (unary_first e).1
      exact ih (unary_first e).2 u
  exact funext fun j => aux _ h j (List.mem_finRange _)

theorem tally_length (x : ℕ) : (tallyBits x).length = x := List.length_replicate

theorem tally_sum (x y : ℕ) : tallyBits x ++ tallyBits y = tallyBits (x+y) := by
  induction x with
  | zero => simp [tallyBits]
  | succ x ih =>
    rw [show tallyBits (x+1) = true :: tallyBits x from List.replicate_succ,
      List.cons_append,ih,Nat.succ_add]
    exact List.replicate_succ.symm

theorem sum_words (f : Fin k → Prog) (g : Fin k → ℕ)
    (h : ∀ i, (f i).eval m d v = tallyBits (g i)) :
    (Prog.onAll (List.finRange k) f).eval m d v = tallyBits (∑ i, g i) := by
  rw [on_all]
  have a (l : List (Fin k)) : (l.flatMap fun i => (f i).eval m d v) =
      tallyBits (l.map g).sum := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons,h,ih,tally_sum,List.map_cons,List.sum_cons]
  have e : (List.finRange k).toFinset = univ := by ext; simp
  rw [a,← List.sum_toFinset _ (List.nodup_finRange k),e]

def Prog.rankOf (r : Fin k → Prog) :=
  Prog.onAll (List.finRange k) (fun j => .op .times (r j.rev) (Prog.toPower j.val))

theorem rank_of (r : Fin k → Prog) (x : Fin k → Fin m)
    (h : ∀ i, (r i).eval m d v = tallyBits (x i).val) :
    (Prog.rankOf r).eval m d v = tallyBits (∑ j : Fin k, (x j.rev).val * m^j.val) := by
  apply sum_words
  intro i
  rw [Prog.eval,h,to_power,wordValue,tally_length,tally_length]

def Prog.printTuple (r : Fin k → Prog) :=
  Prog.onAll (List.finRange k) fun j => .op .cat (r j) (Prog.flag false)

theorem print_tuple (r : Fin k → Prog) (x : Fin k → Fin m)
    (h : ∀ i, (r i).eval m d v = tallyBits (x i).val) :
    (Prog.printTuple r).eval m d v = tupleWord x := by
  rw [Prog.printTuple,on_all]
  simp only [Prog.eval,wordValue,prog_flag,h]
  rfl

end SparseFO
