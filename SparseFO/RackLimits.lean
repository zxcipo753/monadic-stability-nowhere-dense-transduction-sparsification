module
public import SparseFO.RackChild

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} {K : Structures L} {m j w : ℕ}

structure StableInput (K : Structures L) : Prop where
  fin : ∀ X D, K X D → Finite X
  low : HalfStable K

theorem StableInput.pieces (p : StableInput K) : StableInput (PiecesOf K) :=
  ⟨pieces_finite p.fin,bounds_to_half (pieces_stable p.fin (half_to_bounds p.fin p.low))⟩

theorem own_piece {X : Type} {D : StructureOn L X} (h : K X D) : PiecesOf K X D :=
  ⟨X,D,Function.Embedding.refl X,h,fun _ _ _ => Iff.rfl⟩

theorem drop_piece {D : InputFamily L (m+1)} (h : PiecesOf K _ (inputFamily D)) :
    PiecesOf K _ (inputFamily (dropFirst D)) := by
  rw [drop_first]
  exact smaller_piece (push_piece _ _ h)

variable [ShelfKeys L] (a : Fits L w)

def RackFamily (a : Fits L w) (K : Structures L) :=
  SubgraphFamily (ScheduledHosts (UniversalSchedule a) K)

theorem rack_sparse (p : StableInput K) : NowhereDense (RackFamily a K) := by
  obtain ⟨_,t⟩ := stable_encoder a (half_to_bounds p.fin p.low)
  exact subgraph_sparse t.2.1

theorem rack_limit (p : StableInput K) :
    ∃ k, ∀ m (D : StructureOn L (Fin m)), K _ D → ∀ j,
      Selected (UniversalSchedule a) D j → j ≤ k := by
  obtain ⟨k,t⟩ := stable_encoder a (half_to_bounds p.fin p.low)
  refine ⟨k+1,?_⟩
  intro m D mem j sel
  obtain ⟨i,_,_,eq⟩ := t.2.2.2 _ _ mem
  rw [← eq j sel]
  exact Nat.le_of_lt_succ i.isLt

theorem rack_growth (p : StableInput K) {δ : ℝ} (pos : 0 < δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m (D : StructureOn L (Fin m)), K _ D →
      ∀ j (H : RackFor (UniversalSchedule a) m j), Stamped (UniversalSchedule a) D j H →
        (H.size:ℝ)+3 ≤ M*((m:ℝ)+2)^(1+δ) := by
  let _ := shelf_fibers L
  obtain ⟨g,sub⟩ := stable_envelope (half_to_bounds p.fin p.low)
  obtain ⟨_,ok⟩ := scheduled_description a g
  obtain ⟨M,c,t⟩ := scheduled_vertices ok (fun _ _ h n => sub _ _ n h) pos
  refine ⟨M+2,by positivity,?_⟩
  intro m D mem j H st
  have z := t _ _ j mem st.1
  rw [Nat.card_fin,← rack_size st] at z
  rw [add_mul,show (H.size:ℝ)+3 = H.size+1+2 by ring]
  refine add_le_add (z.trans (mul_le_mul_of_nonneg_left ?_ c)) ?_
  · exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  exact le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow
    (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity))

theorem rack_total (p : StableInput K) {δ : ℝ} (pos : 0 < δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m (D : StructureOn L (Fin m)), K _ D →
      ∀ j (H : RackFor (UniversalSchedule a) m j), Stamped (UniversalSchedule a) D j H →
        (H.size:ℝ)+EdgeNumber (H.graph.binary ()) univ ≤ M*((m:ℝ)+2)^(1+δ) := by
  let _ := shelf_fibers L
  obtain ⟨g,sub⟩ := stable_envelope (half_to_bounds p.fin p.low)
  obtain ⟨_,ok⟩ := scheduled_description a g
  obtain ⟨M,c,t⟩ := selected_growth ok (fun _ _ h n => sub _ _ n h) pos
  refine ⟨M,c,?_⟩
  intro m D mem j H st
  obtain ⟨e,_,_,_,adj⟩ := st.2
  have z := (t _ D j mem st.1 _ _ (rack_graph mem st).2
    ⟨e.toEmbedding,fun _ _ u => (adj _ _).mp u⟩).2 univ
  simpa only [card_univ,Fintype.card_fin,Nat.card_fin] using z

end SparseFO
