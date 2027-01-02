module
public import SparseFO.IntervalFiles

@[expose] public section
open Function Finset
namespace SparseFO
variable {n m : ℕ} {L : ℕ → Type} (G : SchemeData L) [SchemeWiring G]
    (c : SymbolIndex L) (s : InputTape m) (x : Fin m) (bank : RequestKind G → WindowCode n)
    (a : AnswersWindows G bank (tapeModel c s x))
    (q : RowBank G m) {B : ℝ} (h : Responds (tapeModel c s x) (rowQuestions G) q B)

include a h in
theorem request_equiv (r : RequestKind G) (b : G.slots → Finset (Fin m)) (l u : ℕ) :
    (bank r).eval (sourceRows b) l u = (q r (windowMarks l u b)).1 :=
  Bool.eq_iff_iff.mpr ((a r b l u).trans (h r _).1.symm)

include a h in
theorem operated_pin (i : RowId G m) (d : OutputCell G) :
    readPoint G bank i d = (q (.inl d) (pinRow G i)).1 := by
  let b := fun j => ({(rowsRadix G m i).2 j} : Finset (Fin m))
  have e : (bank (.inl d)).eval (sourceRows b) 0 1 = (q (.inl d) (pinRow G i)).1 := by
    refine Bool.eq_iff_iff.mpr ((a _ b _ _).trans (Iff.trans ?_ (h _ _).1.symm))
    have t : (windowMarks (I := G.tags) 0 1 b) ∘ Empty.elim =
        pinRow G i ∘ Empty.elim := funext fun j => j.elim
    simp only [rowQuestions,pinnedQuestion,RealSat,t]
    rfl
  rw [readPoint]
  rw [(visit_rows _ _ _).2.1,Descent.eval,e]
  cases (q (.inl d) (pinRow G i)).1 <;> rfl

include a h in
theorem operated_hits : operatedHits G x bank = channelHits G x q := by
  have dir : (operatedHits G x bank).directory = (channelHits G x q).directory :=
    operated_windows _ (request_equiv G c s x bank a q h _ _) _
  have color : (operatedHits G x bank).colors = (channelHits G x q).colors :=
    funext fun u => funext fun i => operated_pin G c s x bank a q h i _
  have links : (operatedHits G x bank).outgoing = (channelHits G x q).outgoing :=
    funext fun b => funext fun i => operated_windows _ (request_equiv G c s x bank a q h _ _) _
  have truth : (operatedHits G x bank).truth = (channelHits G x q).truth :=
    funext fun _ => operated_pin G c s x bank a q h _ _
  generalize operatedHits G x bank = u at *
  generalize channelHits G x q = v at *
  cases u; cases v
  congr

end SparseFO
