module
public import SparseFO.WindowMachine
public import SparseFO.RoutedOutput
public import SparseFO.ChannelCounts

@[expose] public section
open Function Finset
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} (G : SchemeData L) [SchemeWiring G] {m : ℕ}
    (c : SymbolIndex L) (s : InputTape m) (x : Fin m) (r : RowBank G m)

def paidRows : RowBank G m := fun i M => let v := r i M; (v.1,1+v.2)

theorem paid_rows {B : ℝ} (t : Responds (tapeModel c s x) (rowQuestions G) r B) :
    Responds (tapeModel c s x) (rowQuestions G) (paidRows G r) (1+B) := by
  intro i M
  refine ⟨(t i M).1,?_⟩
  simp only [paidRows,Nat.cast_add,Nat.cast_one]
  exact add_le_add le_rfl (t i M).2

def pointReply (l v : ℕ) := r (.inr (.inl ())) (windowMarks l v (fun _ => ∅))

def linkReply (b : G.labels) (i : RowId G m) (l v : ℕ) :=
  let a := rowsRadix G m i
  r (.inr (.inr (b,a.1))) (windowMarks l v (fun j => {a.2 j}))

theorem points_walk :
    let d := runDirectory G (paidRows G r)
    WindowExecution (pointReply G r) (probeHeight (rowTotal G m)) 0 [] d.2 d.1 := by
  have w := window_execution (pointReply G r) (probeHeight (rowTotal G m)) 0 []
  rw [List.append_nil] at w
  exact w

theorem links_walk (b : G.labels) (i : RowId G m) :
    let d := runLinks G (paidRows G r) b i
    WindowExecution (linkReply G r b i) (probeHeight (rowTotal G m)) 0 [] d.2 d.1 := by
  have w := window_execution (linkReply G r b i) (probeHeight (rowTotal G m)) 0 []
  rw [List.append_nil] at w
  exact w

variable [Fintype (L 0)]

def hitWork (u : RowBank G m) :=
  let d := channelHits G x u
  let pos := sourceIndex d (sourceRow G x)
  (runDirectory G u).2 + (∑ z, ∑ j : SlotId d, (runInk G u z (pos j)).2) +
    (∑ z, (runNull G x u z).2) + ∑ b, ∑ j : SlotId d, (runLinks G u b (pos j)).2

theorem hit_work {B : ℝ} (t : Responds (tapeModel c s x) (rowQuestions G) r B) :
    hitWork G x r = rowVisits G c s x r := by
  let d := channelHits G x r
  have h := channel_order G c s x r t
  have e (p : RowId G m → ℕ) :
      ∑ j : SlotId d, p (sourceIndex d (sourceRow G x) j) =
      ∑ i : KeptRow (rowTests G c s x), p i.val :=
    Fintype.sum_equiv (hitEquiv h) _ _ (fun j => congrArg p (source_index d _ h j))
  have a := fun z => e (fun j => (runInk G r z j).2)
  have b := fun z => e (fun j => (runLinks G r z j).2)
  simp only [hitWork,rowVisits,a,b,d]

end
end SparseFO
