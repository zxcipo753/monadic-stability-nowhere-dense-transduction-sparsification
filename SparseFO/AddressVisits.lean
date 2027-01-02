module
public import SparseFO.RoutedOutput
public import SparseFO.IntervalSchedule

@[expose] public section
open Function Finset
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} (G : SchemeData L) [SchemeWiring G] {m : ℕ}
    (c : SymbolIndex L) (s : InputTape m) (x : Fin m) (q : RowBank G m) {B : ℝ}
    (t : Responds (tapeModel c s x) (rowQuestions G) q B)

def hitScans {d : ℕ} {U A N : Type} (f : HitFiles d U A N) (x : Fin d) (b : A) :=
  ∑ i : SlotId f, ∑ _j : SlotId f, ((sourceLists f x b i).length+1)

include t in
theorem routed_count (b : G.labels) :
    (∑ i, (sourceLists (channelHits G x q) (sourceRow G x) b i).length) =
      trueLinks (tapeNeighbor G c s x) b := by
  classical
  let h := channel_order G c s x q t
  rw [trueLinks,sum_indicator,sum_product]
  apply Fintype.sum_equiv (hitEquiv h)
  intro i
  rw [sourceLists,port_vector,source_index _ _ h]
  change (runLinks G q b (keptAt h i)).1.length = _
  rw [(routed_links G c s x t b _).1]
  exact (discover_size (tape_rows_correct G c s x)
    (tape_invariant G c s x b (keptAt h i))).trans (sum_indicator _ _)

include t in
theorem hit_scans (b : G.labels) :
    hitScans (channelHits G x q) (sourceRow G x) b =
      keptCount G c s x * (trueLinks (tapeNeighbor G c s x) b + keptCount G c s x) := by
  unfold hitScans
  simp only [sum_const,card_univ,smul_eq_mul,← mul_sum,sum_add_distrib,mul_one,
    routed_count G c s x q t,SlotId,Fintype.card_fin,hit_size (channel_order G c s x q t)]

def addressVisits :=
  let f := channelHits G x q
  let u := f.directory.length
  let v := Fintype.card (Vertex G.labels (SlotId f))
  m*(u+1) + v*(m+1) + v*v + ∑ b, hitScans f (sourceRow G x) b

include t in
theorem address_visits :
    addressVisits G x q ≤ (4+2*Fintype.card G.labels)*
      (m+portCount G c s x+portEdges G c s x+1)^2 := by
  let h := channel_order G c s x q t
  let u := keptCount G c s x
  let v := portCount G c s x
  let w := m+v+portEdges G c s x+1
  have a : u ≤ v := kept_count G c s x
  have b : (channelHits G x q).directory.length = u := hit_size h
  have y : Fintype.card (Vertex G.labels (SlotId (channelHits G x q))) = v :=
    Fintype.card_congr (Equiv.ofBijective (MapPorts (B := G.labels) (keptAt h))
      ⟨lift_inj (kept_injective h),lift_onto (hitEquiv h).surjective⟩)
  have j : m ≤ w := by unfold w; omega
  have z : v ≤ w := by unfold w; omega
  have e (b : G.labels) :
      hitScans (channelHits G x q) (sourceRow G x) b ≤ 2*w^2 := by
    rw [hit_scans G c s x q t,show 2*w^2 = w*(2*w) by ring]
    apply Nat.mul_le_mul (a.trans z)
    have := stored_count G c s x b
    change _ + u ≤ 2*w
    unfold w; omega
  have r := query_sum e
  dsimp only [addressVisits]
  rw [y,b]
  change m*(u+1)+v*(m+1)+v*v+_ ≤ _*w^2
  rw [add_mul,show 2*Fintype.card G.labels*w^2 = Fintype.card G.labels*(2*w^2) by ring]
  apply Nat.add_le_add _ r
  have t₁ := Nat.mul_le_mul j (by unfold w; omega : u+1 ≤ w)
  have t₂ := Nat.mul_le_mul z (by unfold w; omega : m+1 ≤ w)
  have t₃ := Nat.mul_le_mul z z
  rw [pow_two]; omega

end
end SparseFO
