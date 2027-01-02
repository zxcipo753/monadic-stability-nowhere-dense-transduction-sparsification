module
public import SparseFO.RowWalk

@[expose] public section
open Function Finset
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} (G : SchemeData L) [SchemeWiring G] {m : ℕ}
    (c : SymbolIndex L) (s : InputTape m) (x : Fin m) (r : RowBank G m)
variable [Fintype (L 0)] [Encodable (L 0)]

def RowLedger (i : ℕ) (d : ℕ) :=
  let q := paidRows G r
  let z := channelHits G x q
  let h := probeHeight (rowTotal G m)
  WindowExecution (pointReply G r) h 0 [] (runDirectory G q).2 z.directory ∧
  (∀ b (j : SlotId z), let a := sourceIndex z (sourceRow G x) j
    WindowExecution (linkReply G r b a) h 0 [] (runLinks G q b a).2 (z.outgoing b a)) ∧
  HitOrder (rowTests G c s x) z.directory ∧
  d = hitWork G x q ∧
  PortMatch (physicalHost G x q) (BuiltHost G.desc (tapeModel c s x))
    (physicalPoint G x q) (LocalPoint G.desc (tapeModel c s x)) Vertex.marker Vertex.marker ∧
  ExactFile (physicalHost G x q) (i+1) (physicalPoint G x q) (routedFile G x q i)

theorem row_ledger (i : ℕ) {B : ℝ} (u : 0 ≤ B)
    (t : Responds (tapeModel c s x) (rowQuestions G) r B) :
    ∃ d, RowLedger G c s x r i d ∧ (d:ℝ) ≤ queryCount G c s x i * (1+B) := by
  let q := paidRows G r
  have h := paid_rows G c s x r t
  refine ⟨hitWork G x q,⟨points_walk _ _,fun b j => links_walk _ _ b _,
    channel_order G c s x q h,rfl,routed_output G c s x q h,routed_file G x q i⟩,?_⟩
  rw [hit_work G c s x q h]
  apply (row_visits G c s x h).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  unfold queryCount
  omega

end
end SparseFO
