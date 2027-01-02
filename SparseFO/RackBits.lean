module
public import SparseFO.RackMasks

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} {m n b k : ℕ} {T U W : Type}

theorem same_window {a c : ℕ → ℕ → Bool × ℕ}
    (bits : ∀ l u, (a l u).1 = (c l u).1) (h l : ℕ) :
    (windowRun a h l).1 = (windowRun c h l).1 := by
  induction h generalizing l with
  | zero => simp only [windowRun,bits]
  | succ h ih =>
    simp only [windowRun,bits]
    split
    · simp only [ih]
    rfl

theorem same_rack (F : SchemeData L) [SchemeWiring F] (x : Fin m)
    (q r : RowBank F m) (bits : ∀ i M, (q i M).1 = (r i M).1) :
    rackRows F x q = rackRows F x r := by
  have eq : channelHits F x q = channelHits F x r := by
    unfold channelHits
    congr 1
    · exact same_window (fun _ _ => bits _ _) _ _
    · exact funext fun _ => funext fun _ => bits _ _
    · exact funext fun _ => funext fun _ => same_window (fun _ _ => bits _ _) _ _
    exact funext fun _ => bits _ _
  dsimp only [rackRows,physicalPoint]
  rw [eq]

variable [ShelfKeys L] [Fintype U] [Encodable U] (a : Fits L (k+1))
    (R : GraphReader L T) (S : GraphReader (StepSymbol L T) U)
    (x : RackView U (m+1) n) (s : Simple x.adj)

def scanView (layout : SliceLayout L) (i : ℕ) : ℕ ⊕ ℕ :=
  let p := guardQuestion layout R S a i
  let ink : MarkInput n (U ⊕ Empty) := Sum.elim x.colors Empty.elim
  if useView x s (testNumbers U) p ink then .inl i else .inr (i+1)

def rowsView (layout : SliceLayout L) (i : ℕ) : RowBank (UniversalSchedule a i) (m+1) :=
  let F := UniversalSchedule a i
  let p := rowFeed F R S layout
  let back := copyBack x.positions
  let pages := fun j => useView x s (windowNumbers U F) (p j).result
  fun j M => (pages j (copyColors x.colors back (fun u t => decide (t ∈ M u))),1)

def emitView (layout : SliceLayout L) (i : ℕ) : RackOutput a (m+1) :=
  ⟨i+1,rackRows (UniversalSchedule a i) 0 (rowsView a R S x s layout i)⟩

variable {v : Fin n ≃ W} {G : Facts U Unit Empty W} {z : Fin (m+1) → W}

variable [PagePlan]

theorem scan_view (h : ViewOf x v G z) :
    scanView a R S x s (numericLayout L) = guardNext (issueTest a R S v G z) := by
  have e : (Sum.elim x.colors (Empty.elim : Empty → Fin n → Bool)) =
      indexedMarks v (markedHost G z (Empty.elim : Empty → Finset (Fin (m+1)))) := by
    rw [h.2.1]
    funext i
    cases i with
    | inl j => rfl
    | inr j => exact j.elim
  funext i
  dsimp only [scanView]
  rw [e,use_view x s h]
  rfl

theorem emit_view (h : ViewOf x v G z) (i : ℕ) :
    emitView a R S x s (numericLayout L) i = issueResult a R S v G z i := by
  dsimp only [emitView,issueResult]
  apply congrArg (Sigma.mk (β := RackFor (UniversalSchedule a) (m+1)) (i+1))
  apply same_rack
  intro j M
  dsimp only [rowsView,paidRows]
  rw [h.2.1,h.2.2.1,use_view x s h]
  rfl

end SparseFO
