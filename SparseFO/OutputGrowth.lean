module
public import SparseFO.SelectedGrowth
public import SparseFO.GeneratedRun

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} {K : Structures L} {G : SchemeData L} [SchemeWiring G]
  {X : Type} [DecidableEq X] {n : ℕ} (c : SymbolIndex L)

theorem generated_embedding (H : FiniteTable X) (l : LayoutCode G.slots)
    (e : CandidateOrder G.tags G.slots X n) :
    EmbeddedOutput ((GraphHost (ReadBits (generatedBits c H l e))).binary ())
      ((BuiltHost G.desc (SuppliedData c H)).binary ()) := by
  unfold generatedBits
  rw [matrix_equal]
  have inj := (row_bijection (scan_rows G.desc c H l e)).1
  exact ⟨⟨_,lift_inj inj⟩,fun x y => (lift_edge inj (packed_edges G.desc c H l e) x y).mp⟩

theorem empty_size (T : SchemeData L) (f : L 0 → Bool) (s : Finset (Vertex T.labels Empty)) :
    s.card + EdgeNumber ((GraphHost (ReadBits (noRows T f))).binary ()) s ≤ 1 := by
  let G := ReadBits (noRows T f)
  have one := (empty_host G 0).1
  have small : s.card ≤ 1 :=
    Finset.card_le_one.mpr (fun x _ y _ => (one x).trans (one y).symm)
  have zero : IncCount (Edge G) s s = 0 := by
    apply sum_eq_zero
    intro x _
    have e : s.filter (Edge G x) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y h
      have t := (mem_filter.mp h).2
      rw [one x,one y] at t
      exact t
    rw [e,card_empty]
  change s.card + IncCount (Edge G) s s / 2 ≤ 1
  rw [zero]
  exact small

variable [Encodable (Σ n, L n)] [Fintype (PositiveSymbols L)]
  [Encodable (PositiveSymbols L)] {w : ℕ} (a : Fits L w)

/-- Size counts vertices and undirected edges of the emitted graph.
The intermediate matrix, which still has duplicate rows, is excluded. -/
theorem output_growth (fin : ∀ X D, K X D → Finite X) (low : HalfStable K)
    {ε : ℝ} (eps : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (m : ℕ) (H : FiniteTable (Fin m)), K _ (SuppliedData c H) →
      let T := GraphHost (ReadBits (DirectGraph c a H))
      ∀ s, (Finset.card s : ℝ) + EdgeNumber (T.binary ()) s ≤ C * ((m:ℝ)+2)^(1+ε) := by
  obtain ⟨h,sub⟩ := stable_envelope (half_to_bounds fin low)
  have all := cutoff_valid c h a
  let _ : ∀ n, Countable (L n) := fun n =>
    Function.Injective.countable (f := fun x : L n => (⟨n,x⟩ : Σ n, L n)) (by
      intro i j e; cases e; rfl)
  obtain ⟨C,nn,b⟩ := selected_growth all (fun _ _ t u => sub _ _ u t) eps
  refine ⟨C+1,by linarith,?_⟩
  intro m H mem
  have sel : Selected (UniversalSchedule a) (SuppliedData c H) (DirectIndex c a H + 1) :=
    .inr ⟨⟨H.point⟩,_,(direct_index c a H).1,rfl⟩
  have g := b _ _ _ mem sel _ _ (graph_simple _)
    (generated_embedding c H (selectedLayout c a H) (selectedRows c a H))
  intro T s
  have t := g.2 s
  rw [Nat.card_fin] at t
  exact t.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end
end SparseFO
