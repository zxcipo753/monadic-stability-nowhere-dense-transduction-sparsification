module
public import SparseFO.RowVectors

@[expose] public section
open Filter Function Finset
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {U V X : Type} {s : RowLanguage L U V} {K : Structures L}
    {p : Sentence U V Empty 2}

abbrev TestStage (L : ℕ → Type) := Finset (RowQuery L) × ℕ

structure CounterRows (s : RowLanguage L U V) (K : Structures L)
    (p : Sentence U V Empty 2) (t : TestStage L) where
  space : Type
  data : StructureOn L space
  mem : K space data
  a : ℕ → space
  b : ℕ → space
  ladder : ∀ i j, i ≤ t.2 → j ≤ t.2 → (ProbeAt (RowFacts s data) p (a i) (b j) ↔ i ≤ j)
  equal : ∀ i, i ≤ t.2 → Matching data (SectionSet s data) t.1 (a i) (a 0)

theorem counter_rows {t : TestStage L} {D : StructureOn L X} (mem : K X D)
    (h : ¬ RowBound D (SectionSet s D) t.1 (ProbeAt (RowFacts s D) p) (t.2+1)) :
    Nonempty (CounterRows s K p t) := by
  unfold RowBound at h
  push Not at h
  obtain ⟨a,b,lad,same⟩ := h
  let f := fun i : ℕ => (⟨min i t.2,by omega⟩ : Fin (t.2+1))
  refine ⟨⟨X,D,mem,a ∘ f,b ∘ f,fun i j il jl => (lad _ _).trans ?_,
    fun _ _ => same _ _⟩⟩
  simp [f,Fin.le_def,min_eq_left il,min_eq_left jl]

theorem no_counter_family (good : ∀ X D, K X D → SupportedFacts s D)
    (nd : ∀ r, ∃ k, ∀ X D, K X D → ¬ CliqueMinor (AtPair D s.edge) r k)
    (c : ∀ t, CounterRows s K p t) : False := by
  let W := fun i => (c i).space
  let _ : ∀ i, Nonempty (W i) := fun i => ⟨(c i).a 0⟩
  let F := fun i => (c i).data
  let u := Ultrafilter.of (atTop : Filter (TestStage L))
  let D := LimitModel F u
  let a := fun i t => (c t).a i
  let b := fun i t => (c t).b i
  have high (i : TestStage L) : Mean u fun t => i ≤ t :=
    (eventually_ge_atTop i).filter_mono (Ultrafilter.of_le _)
  have lad (i j) : ProbeAt (RowFacts s D) p (LiftPoint u (a i)) (LiftPoint u (b j)) ↔ i ≤ j := by
    apply (probe_limit s F u p (a i) (b j)).trans
    apply Iff.trans _ (mean_const u (i ≤ j))
    exact eventually_congr (Eventually.mono (high (∅,max i j)) fun t h =>
      (c t).ladder i j (le_trans (le_max_left _ _) h.2) (le_trans (le_max_right _ _) h.2))
  have same : SameRows D (SectionSet s D) (fun i => LiftPoint u (a i)) := by
    apply all_rows_equal
    intro q i
    apply coincidence_limit s F u q (a i) (a 0)
    exact Eventually.mono (high ({q},i)) fun t h => (c t).equal i h.2 q
      (h.1 (mem_singleton_self _))
  have sparse : ∀ r, ∃ k, ¬ CliqueMinor (AtPair D s.edge) r k := by
    apply sparse_limit F u
    intro r
    obtain ⟨k,h⟩ := nd r
    exact ⟨k,fun i => h _ _ (c i).mem⟩
  have defn : PairTest D (SectionSet s D) (AtPair D s.edge) := by
    apply over_congr (bare_over D s.edge (SectionSet s D))
    intro v
    have eq : AtTwo (v (.inl ())) (v (.inr ())) = v := by
      funext i
      rcases i with ⟨⟩|⟨⟩ <;> rfl
    have emp : (Empty.elim : Empty → Finset (Ultra u W)) = fun _ => ∅ :=
      funext fun z => z.elim
    simp only [Interp,AtPair,comp_apply,eq,emp]
  obtain ⟨sym,support⟩ := supported_limit s F u (fun i => good _ _ (c i).mem)
  exact no_equal_ladder defn sym sparse support same lad

/-- A common finite set of original-language tests works on the entire class.
The second clause allows any partition refining equality of the answer vectors. -/
theorem row_separation (s : RowLanguage L U V) (K : Structures L)
    (good : ∀ X D, K X D → SupportedFacts s D)
    (nd : ∀ r, ∃ k, ∀ X D, K X D → ¬ CliqueMinor (AtPair D s.edge) r k)
    (p : Sentence U V Empty 2) :
    ∃ S : Finset (RowQuery L), ∃ l : ℕ, 0 < l ∧ ∀ X D, K X D →
      RowBound D (SectionSet s D) S (ProbeAt (RowFacts s D) p) l ∧
      ∀ n m (a b : Fin n → X), (∀ i j, ProbeAt (RowFacts s D) p (a i) (b j) ↔ i ≤ j) →
        ∀ c : Fin n → Fin m,
          (∀ i j, c i = c j → Matching D (SectionSet s D) S (a i) (a j)) →
          n ≤ (l-1)*m := by
  suffices h : ∃ t : TestStage L, ∀ X D, K X D →
      RowBound D (SectionSet s D) t.1 (ProbeAt (RowFacts s D) p) (t.2+1) by
    obtain ⟨t,g⟩ := h
    exact ⟨t.1,t.2+1,Nat.succ_pos _,fun X D k =>
      ⟨g X D k,fun _ _ => vector_multiplicity (g X D k)⟩⟩
  by_contra! fail
  apply no_counter_family (p := p) good nd
  intro t
  exact Classical.choice (by
    obtain ⟨X,D,k,h⟩ := fail t
    exact counter_rows k h)

end SparseFO
