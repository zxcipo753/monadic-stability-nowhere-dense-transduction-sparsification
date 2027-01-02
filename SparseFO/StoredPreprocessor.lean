module
public import SparseFO.AssemblyExecution

@[expose] public section
open Function Finset
namespace SparseFO
variable {n m k : ℕ} {P : Type} {g : BitStore} {E : Fin n → Fin n → Prop}

theorem visible_bits (n : ℕ) (d : BitStore) :
    visibleNames (readSet n d) = pickNames (MaskOp.eval n d (.read 0)) := by
  rw [visibleNames,readSet,pickNames]
  apply List.filter_congr
  intro i _
  apply Bool.eq_iff_iff.mpr
  simp

theorem slot_bits (n : ℕ) (d : BitStore) (x : Fin n) :
    pinOffset (pinAt (readSet n d) x) =
      slotSearch x (pickNames (MaskOp.eval n d (.read 0))) := by
  simp only [pinAt,pinOffset,visible_bits]

def writeObject (n : ℕ) (g : BitStore) (f : P ≃ Fin m) (p : GraphQuestion P k)
    (c : CodeOrders n g p) := stackAssembly (indexedPanel n g p c) (fun j => (f j).val)

theorem write_object (f : P ≃ Fin m) (p : GraphQuestion P k) (c : CodeOrders n g p) :
    writeObject n g f p c = objectCode n g f p c := stack_assembly _ _

def storeQuestion (n : ℕ) (g : BitStore) (f : P ≃ Fin m) (p : GraphQuestion P k) :
    Trunc {t : ReadyTape n // ∃ c : CodeOrders n g p, t = (writeObject n g f p c).map relocate} :=
  (binderFiles ((emitQuestion p).2 (readDepth n g p))).map fun c => ⟨_,c,rfl⟩

theorem answer_stored (e : ShowsGraph g E) (s : Simple E) (f : P ≃ Fin m)
    (p : GraphQuestion P k) (small : k ≤ 1) (c : CodeOrders n g p)
    (a : MarkInput n P) (u : Fin k → Fin n) :
    answerCode ((writeObject n g f p c).map relocate) f a u = true ↔ Sat (assignment E a) p u := by
  rw [write_object]
  exact object_answer e s f p small c a u

def allAnswers (e : ShowsGraph g E) (s : Simple E) (f : P ≃ Fin m)
    (p : GraphQuestion P k) (small : k ≤ 1) :=
  (storeQuestion n g f p).lift (fun t (a : MarkInput n P) =>
    let row := executeTape t.val (storeMarks f a)
    fun u : Fin k → Fin n => answerAt row u) (by
      rintro ⟨_,c,rfl⟩ ⟨_,d,rfl⟩
      funext a u
      exact Bool.eq_iff_iff.mpr ((answer_stored e s f p small c a u).trans
        (answer_stored e s f p small d a u).symm))

theorem all_answers (e : ShowsGraph g E) (s : Simple E) (f : P ≃ Fin m)
    (p : GraphQuestion P k) (small : k ≤ 1) (a : MarkInput n P) (x : Fin k → Fin n) :
    allAnswers e s f p small a x = true ↔ Sat (assignment E a) p x := by
  unfold allAnswers
  generalize storeQuestion n g f p = t
  induction t using Trunc.ind with
  | _ t =>
    obtain ⟨_,c,rfl⟩ := t
    exact answer_stored e s f p small c a x

end SparseFO
