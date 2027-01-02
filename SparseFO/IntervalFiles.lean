module
public import SparseFO.IntervalExecution
public import SparseFO.RoutedOutput

@[expose] public section
open Function Finset
namespace SparseFO
variable {n i j k : ℕ} {c : WindowCode n} {p : BitStore} {y : List ℕ}

open Encodable

def sourceRows {A : Type} [Fintype A] [Encodable A] {m : ℕ} (a : A → Finset (Fin m)) :=
  storeMarks fintypeEquivFin (fun j x => decide (x ∈ a j))

theorem source_rows {A : Type} [Fintype A] [Encodable A] {m : ℕ} (a : A → Finset (Fin m)) :
    SourceMarks (sourceRows a) a := by
  intro j x
  simp [sourceRows,storeMarks,readStore,rowRead]

theorem operated_windows (b : ℕ → ℕ → Bool × ℕ) (h : ∀ l u, c.eval p l u = (b l u).1)
    (d : ℕ) :
    (visitRows (descentCode d) c p).2 = (windowRun b d 0).1 := by
  have t (r l : ℕ) : (probeTree (c.eval p) r l).1 = (windowRun b r l).1 := by
    induction r generalizing l with
    | zero => simp only [probeTree,windowRun,h]
    | succ r ih =>
      simp only [probeTree,windowRun,h]
      split <;> simp only [ih]
  rw [(visit_rows _ _ _).2.1,descent_eval,List.append_nil,t]

variable {L : ℕ → Type} (G : SchemeData L) [SchemeWiring G] {m : ℕ}
    (x : Fin m) (bank : RequestKind G → WindowCode n)

def readPoint (i : RowId G m) (d : OutputCell G) : Bool :=
  let a := sourceRows (fun j => {(rowsRadix G m i).2 j})
  !((visitRows .single (bank (.inl d)) a).2.isEmpty)

def operatedHits : HitFiles (rowTotal G m) (G.tags ⊕ G.marks) G.labels (L 0) where
  directory := (visitRows (descentCode (probeHeight (rowTotal G m)))
    (bank (.inr (.inl ()))) (sourceRows (m := m) (fun _ : G.slots => ∅))).2
  colors u i := readPoint G bank i (.mark (rowsRadix G m i).1 u)
  outgoing b i :=
    let a := rowsRadix G m i
    (visitRows (descentCode (probeHeight (rowTotal G m))) (bank (.inr (.inr (b,a.1))))
      (sourceRows (fun j => {a.2 j}))).2
  truth z := readPoint G bank ((rowsRadix G m).symm (G.desc.book.real,fun _ => x)) (.truth z)

def AnswersWindows (D : StructureOn L (Fin m)) :=
  ∀ (r : RequestKind G) (a : G.slots → Finset (Fin m)) l u,
    (bank r).eval (sourceRows a) l u = true ↔
      RealSat D (rowQuestions G r) (windowMarks l u a) Empty.elim

end SparseFO
