module
public import SparseFO.Forth

@[expose] public section
open Filter
open scoped Classical
namespace SparseFO

variable {L T : ℕ → Type} {J K : Type} (R : J → Expansion L T) (a b : K → J)

abbrev DiagramMaps := ∀ k, Set ((R (a k)).space × (R (b k)).space)
abbrev Regions := ∀ i, Set (R i).space

structure StepModel where
  base : Regions R
  small : ∀ i, (base i).Countable
  elem : ∀ i, ElementaryBase (R i).full (base i)
  maps : DiagramMaps R a b
  valid : ∀ k, Narrow (R (a k)) (R (b k)) (maps k)
  contains : ∀ k z, z ∈ maps k → z.1 ∈ base (a k) ∧ z.2 ∈ base (b k)

variable {R a b}

def Advances (s t : StepModel R a b) :=
  (∀ i, s.base i ⊆ t.base i) ∧ ∀ k, s.maps k ⊆ t.maps k ∧
  (∀ x ∈ s.base (a k), x ∈ PublicSet (R (a k)) → ∃ y, (x,y) ∈ t.maps k) ∧
    ∀ y ∈ s.base (b k), y ∈ PublicSet (R (b k)) → ∃ x, (x,y) ∈ t.maps k

variable [Countable K] [∀ n, Countable (L n)] [∀ i, Nonempty (R i).space]

theorem enclose_maps {S : Regions R} (c : ∀ i, (S i).Countable)
    {G : DiagramMaps R a b} (h : ∀ k, Narrow (R (a k)) (R (b k)) (G k)) :
    ∃ t : StepModel R a b, (∀ i, S i ⊆ t.base i) ∧ t.maps = G := by
  let U := Σ i, (R i).space
  let left := fun k (z : (R (a k)).space × (R (b k)).space) => (⟨a k,z.1⟩ : U)
  let right := fun k (z : (R (a k)).space × (R (b k)).space) => (⟨b k,z.2⟩ : U)
  let W := ⋃ k, (left k '' G k ∪ right k '' G k)
  have small : W.Countable := Set.countable_iUnion (fun k =>
    ((h k).1.image (left k)).union ((h k).1.image (right k)))
  have step (i) : ∃ T, S i ∪ (fun x : (R i).space => (⟨i,x⟩ : U)) ⁻¹' W ⊆ T ∧ T.Countable ∧ ElementaryBase (R i).full T := by
    have inj : Function.Injective (fun x : (R i).space => (⟨i,x⟩ : U)) := by
      intro x y e
      simpa using e
    exact small_hull _ _ ((c i).union (small.preimage inj))
  choose M sub cnt el using step
  have inside (k z) (hz : z ∈ G k) : z.1 ∈ M (a k) ∧ z.2 ∈ M (b k) :=
    ⟨sub _ (Or.inr (Set.mem_iUnion.mpr ⟨k,Or.inl ⟨_,hz,rfl⟩⟩)),
      sub _ (Or.inr (Set.mem_iUnion.mpr ⟨k,Or.inr ⟨_,hz,rfl⟩⟩))⟩
  exact ⟨⟨M,cnt,el,G,h,inside⟩,fun i _ t => sub i (Or.inl t),rfl⟩

theorem common_domains (sat : ∀ i, Saturated (R i).full) {S : Regions R}
    (c : ∀ i, (S i).Countable) {G : DiagramMaps R a b}
    (h : ∀ k, Narrow (R (a k)) (R (b k)) (G k)) :
    ∃ M : Regions R, (∀ i, S i ⊆ M i ∧ (M i).Countable ∧ ElementaryBase (R i).full (M i)) ∧
      ∀ k, Identifies (R (a k)) (R (b k)) (M (a k)) (M (b k)) (G k) := by
  obtain ⟨start,first,eq⟩ := enclose_maps c h
  have step (s : StepModel R a b) : ∃ t, Advances s t := by
    choose H ok sub cover using fun k => both_ways (sat _) (sat _) (s.valid k)
      (s.small (a k)) (s.small (b k))
    obtain ⟨t,m,e⟩ := enclose_maps (a := a) (b := b) s.small ok
    refine ⟨t,m,fun k => ?_⟩
    rw [e]
    exact ⟨sub k,cover k⟩
  choose next hn using step
  let seq := fun n : ℕ => next^[n] start
  have grow (n) : Advances (seq n) (seq (n+1)) := by
    rw [show seq (n+1) = next (seq n) from Function.iterate_succ_apply' _ _ _]
    exact hn _
  have inc (i) : Monotone (fun n => (seq n).base i) :=
    monotone_nat_of_le_succ fun n => (grow n).1 i
  have mono (k) : Monotone (fun n => (seq n).maps k) :=
    monotone_nat_of_le_succ fun n => ((grow n).2 k).1
  let M : Regions R := fun i => ⋃ n, (seq n).base i
  refine ⟨M,fun i => ⟨fun _ u => Set.mem_iUnion.mpr ⟨0,first i u⟩,
    Set.countable_iUnion (fun n => (seq n).small i),elementary_union (inc i)
      (fun n => (seq n).elem i)⟩,fun k => ?_⟩
  have valid := graph_union (mono k) (fun n => (seq n).valid k)
  have data : Identifies (R (a k)) (R (b k)) (M (a k)) (M (b k)) (⋃ n, (seq n).maps k) := by
    apply realize_graph valid.2
    · intro z t
      obtain ⟨n,u⟩ := Set.mem_iUnion.mp t
      have p := (seq n).contains k z u
      exact ⟨Set.mem_iUnion.mpr ⟨n,p.1⟩,Set.mem_iUnion.mpr ⟨n,p.2⟩⟩
    · intro x t v
      obtain ⟨n,u⟩ := Set.mem_iUnion.mp t
      obtain ⟨y,p⟩ := ((grow n).2 k).2.1 x u v
      exact ⟨y,Set.mem_iUnion.mpr ⟨n+1,p⟩⟩
    intro y t v
    obtain ⟨n,u⟩ := Set.mem_iUnion.mp t
    obtain ⟨x,p⟩ := ((grow n).2 k).2.2 y u v
    exact ⟨x,Set.mem_iUnion.mpr ⟨n+1,p⟩⟩
  obtain ⟨e,fix,all⟩ := data
  exact ⟨e,fun z u => fix z (Set.mem_iUnion.mpr ⟨0,show z ∈ start.maps k by rwa [eq]⟩),all⟩


variable [∀ i, Countable (R i).space]

def FullExtension (A : Expansion L T) (U : Ultrafilter ℕ)
    (S : Set (PowerSpace U A.space)) :=
  S.Countable ∧ ElementaryBase (PowerModel A.full U) S ∧
    Set.range (DiagonalAt U) ⊆ S ∧ Function.Injective (DiagonalAt (W := A.space) U) ∧
    ∀ (I P : Type) (p : RealFO L P I) (m : P → Finset A.space) (x : I → A.space),
      RealSat (PowerModel A.full U) p (fun j => (m j).image (DiagonalAt U)) (DiagonalAt U ∘ x) ↔
        RealSat A.full p m x

/-- One simultaneous construction covers the identification between
different reducts as well as all requested maps from a reduct to itself. -/
theorem common_extensions {G : DiagramMaps R a b}
    (h : ∀ k, TraceGraph (R (a k)) (R (b k)) (G k)) :
    ∃ (U : Ultrafilter ℕ) (M : Regions (fun i => Big (R i) U)),
      (∀ i, FullExtension (R i) U (M i)) ∧
      ∀ k, Identifies (Big (R (a k)) U) (Big (R (b k)) U)
        (M (a k)) (M (b k)) (Raised U (G k)) := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let B := fun i => Big (R i) U
  let _ : ∀ i, Nonempty (B i).space := fun i =>
    ⟨DiagonalAt U (Classical.ofNonempty : (R i).space)⟩
  have sat (i) : Saturated (B i).full := saturated_power (Ultrafilter.of_le _) (R i).full
  let S : Regions B := fun i => Set.range (DiagonalAt (W := (R i).space) U)
  let H : DiagramMaps B a b := fun k => Raised U (G k)
  have good (k) : Narrow (B (a k)) (B (b k)) (H k) :=
    raised_graph U ⟨Set.to_countable _,h k⟩
  obtain ⟨M,el,maps⟩ := common_domains (R := B) (a := a) (b := b) (G := H) (S := S)
    sat (fun _ => Set.countable_range _) good
  exact ⟨U,M,fun i => ⟨(el i).2.1,(el i).2.2,(el i).1,
    diagonal_elementary U (R i).full⟩,maps⟩


end SparseFO
