module
public import SparseFO.IndexedPanel

@[expose] public section
open Finset Function
namespace SparseFO
variable {n k m : ℕ} {P : Type} {E : Fin n → Fin n → Prop} {g : BitStore}

def objectCode (n : ℕ) (g : BitStore) (f : P ≃ Fin m) (p : GraphQuestion P k)
    (c : CodeOrders n g p) := tapeOf (fun i => (f i).val) (indexedPanel n g p c)

def answerCode (t : ReadyTape n) (f : P ≃ Fin m) (a : MarkInput n P) (x : Fin k → Fin n) :=
  answerAt (executeTape t (storeMarks f a)) x

theorem object_answer (e : ShowsGraph g E) (s : Simple E) (f : P ≃ Fin m)
    (p : GraphQuestion P k) (small : k ≤ 1) (c : CodeOrders n g p)
    (a : MarkInput n P) (x : Fin k → Fin n) :
    answerCode ((objectCode n g f p c).map relocate) f a x = true ↔ Sat (assignment E a) p x := by
  rw [answerCode,objectCode,tape_answer _ _ _ _ (marks_project f a),(indexed_panel e s p c).2]
  exact panel_answers p small s a x

/-- The compiled tape can be retained and reused before the marks are known. -/
def makeStore (n : ℕ) (g : BitStore) (f : P ≃ Fin m) (p : GraphQuestion P k) :
    Trunc {t : ReadyTape n // ∃ c : CodeOrders n g p, t = (objectCode n g f p c).map relocate} :=
  (binderFiles ((emitQuestion p).2 (readDepth n g p))).map fun c => ⟨_,c,rfl⟩

def readStoreAnswers (e : ShowsGraph g E) (s : Simple E) (f : P ≃ Fin m)
    (p : GraphQuestion P k) (small : k ≤ 1) :=
  (makeStore n g f p).lift (fun t => answerCode (k := k) t.val f) (by
    rintro ⟨_,c,rfl⟩ ⟨_,d,rfl⟩
    funext a x
    exact Bool.eq_iff_iff.mpr ((object_answer e s f p small c a x).trans
      (object_answer e s f p small d a x).symm))

theorem read_store_answers (e : ShowsGraph g E) (s : Simple E) (f : P ≃ Fin m)
    (p : GraphQuestion P k) (small : k ≤ 1) (a : MarkInput n P) (x : Fin k → Fin n) :
    readStoreAnswers e s f p small a x = true ↔ Sat (assignment E a) p x := by
  unfold readStoreAnswers
  generalize makeStore n g f p = t
  induction t using Trunc.ind with
  | _ t =>
    obtain ⟨_,c,rfl⟩ := t
    exact object_answer e s f p small c a x

end SparseFO
