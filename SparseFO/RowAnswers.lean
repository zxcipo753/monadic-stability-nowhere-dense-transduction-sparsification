module
public import SparseFO.RowChannels

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} (G : SchemeData L) [SchemeWiring G] {m : ℕ}
    (c : SymbolIndex L) (s : InputTape m) (x : Fin m)

variable {r : RowBank G m} {B : ℝ}
    (t : Responds (tapeModel c s x) (rowQuestions G) r B)

include t in
theorem routed_directory :
    (runDirectory G r).1 = (tapeDirectory G c s x).1 ∧
    ((runDirectory G r).2:ℝ) ≤ (tapeDirectory G c s x).2*B := by
  let h := fun i j => t (.inr (.inl ())) (windowMarks i j (fun _ => ∅))
  exact window_run _ (rowWindow (rowTests G c s x) (fun _ => true))
    (fun i j => ⟨(h i j).1.trans (point_window G c s x i j),(h i j).2⟩) _ _

include t in
theorem routed_links (b : G.labels) (i : KeptRow (rowTests G c s x)) :
    (runLinks G r b i).1 = (tapeLinks G c s x b i).1 ∧
    ((runLinks G r b i).2:ℝ) ≤ (tapeLinks G c s x b i).2*B := by
  let h := fun l u => t (.inr (.inr (b,(rowsRadix G m i).1)))
    (windowMarks l u (fun j => {(rowsRadix G m i).2 j}))
  exact window_run _ (rowWindow (rowTests G c s x) (tapeNeighbor G c s x b i))
    (fun l u => ⟨(h l u).1.trans (link_window G c s x b i l u),(h l u).2⟩) _ _

include t in
theorem routed_ink (u : G.tags ⊕ G.marks) (i : KeptRow (rowTests G c s x)) :
    (runInk G r u i).1 = (storedTable G c s x).marks u i ∧
    ((runInk G r u i).2:ℝ) ≤ B := by
  have v := t (.inl (.mark (rowsRadix G m i).1 u)) (pinRow G i)
  exact ⟨Bool.eq_iff_iff.mpr (v.1.trans (pinned_row _ _ _ _ _ _)),v.2⟩

include t in
theorem routed_null (z : L 0) :
    (runNull G x r z).1 = (storedTable G c s x).truth z ∧
    ((runNull G x r z).2:ℝ) ≤ B := by
  have v := t (.inl (.truth z)) (pinRow G (matrixIndex (rowsRadix G m) x))
  exact ⟨Bool.eq_iff_iff.mpr (v.1.trans (pinned_row _ _ _ _ _ _)),v.2⟩

def channelTable (u : RowBank G m) : BitTables (G.tags ⊕ G.marks) G.labels (L 0)
    (KeptRow (rowTests G c s x)) where
  marks z i := (runInk G u z i).1
  edge b i j := decide (j.val.val ∈ (runLinks G u b i).1)
  truth z := (runNull G x u z).1

include t in
theorem routed_table : channelTable G c s x r = storedTable G c s x := by
  have edges : (channelTable G c s x r).edge = (storedTable G c s x).edge := by
    funext b i j
    apply Bool.eq_iff_iff.mpr
    simp only [channelTable,(routed_links G c s x t b i).1,decide_eq_true_eq,tape_links]
    exact ⟨fun h => h.2,fun h => ⟨rfl,h⟩⟩
  have marks : (channelTable G c s x r).marks = (storedTable G c s x).marks :=
    funext fun u => funext fun i => (routed_ink G c s x t u i).1
  have bits : (channelTable G c s x r).truth = (storedTable G c s x).truth :=
    funext fun z => (routed_null G c s x t z).1
  let p := channelTable G c s x r
  change BitTables.mk p.marks p.edge p.truth = _
  unfold p
  rw [marks,edges,bits]

end
end SparseFO
