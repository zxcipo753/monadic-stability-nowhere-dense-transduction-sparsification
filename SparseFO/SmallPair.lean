module
public import SparseFO.TwoPositions

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {X I J : Type} {D : StructureOn L X} {M : Set X}
  {a b : X} {S : Set X}

theorem pair_by_witness (el : ElementaryBase D M)
    (h : ∀ R, PairTest D M R → R a b → ∃ u ∈ M, R u b) : ApartAt D M a b := by
  let A : Set (Set (Unit → X)) := {s | ∃ R, PairTest D M R ∧ R a b ∧
    ∀ u ∈ M, R u b → Point u ∈ s}
  have finite (t : Finset (Set (Unit → X))) (sub : ↑t ⊆ A) :
      (⋂₀ (t : Set (Set (Unit → X)))).Nonempty := by
    have ex (i : ↥t) : ∃ R, PairTest D M R ∧ R a b ∧
        ∀ u ∈ M, R u b → Point u ∈ i.val := sub i.property
    choose R hr hit g using ex
    obtain ⟨u,hu,t⟩ := h (fun x y => ∀ i, R i x y) (over_all hr) hit
    exact ⟨Point u,Set.mem_sInter.mpr (fun _ e => g ⟨_,e⟩ _ hu (t _))⟩
  obtain ⟨P,hP⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty A finite
  have yes (R) (hr : PairTest D M R) (hit : R a b) : Mean P (fun u => R (u ()) b) :=
    hP (show {u | R (u ()) b} ∈ A from ⟨R,hr,hit,fun _ _ t => t⟩)
  have tr : Traces D M (Point a) P := by
    refine ⟨hP (show {u | InBase M u} ∈ A from ⟨fun x _ => x = x,
      larger_base (plain_eq D _ _) (Set.empty_subset _),rfl,fun u hu _ _ => hu⟩),?_⟩
    intro T ht
    have g : PairTest D M (fun x _ => T (Point x)) := over_pre ht Sum.inl
    exact ⟨yes _ g,fun t => Classical.byContradiction (fun bad =>
      (mean_neg P T).mp (yes (fun x _ => ¬ T (Point x)) (over_not g) bad) t)⟩
  by_contra bad
  obtain ⟨R,hr,t,no⟩ := lacks_trace el tr bad
  exact no (yes (fun u v => R (Point u) (Point v)) hr t)

theorem narrow_pair [∀ n, Countable (L n)] (el : ElementaryBase D M)
    (sep : SeparateAt D M a b) (small : S.Countable) (sub : S ⊆ M) :
    ∃ N, S ⊆ N ∧ N ⊆ M ∧ N.Countable ∧ ElementaryBase D N ∧ SeparateAt D N a b := by
  let _ : Nonempty X := ⟨a⟩
  let B := {Z : Set X // Z.Countable ∧ Z ⊆ M}
  have step (Z : B) : ∃ W : B, Z.val ⊆ W.val ∧ ElementaryBase D W.val ∧
      ∀ R, PairTest D Z.val R → R a b → ∃ y ∈ W.val, R y b := by
    let T := {R : (TwoRoles → X) → Prop // Over D Z.val R ∧ R (AtTwo a b)}
    have ct : Countable T :=
      (countable_over D _ Z.property.1).mono (fun _ h => h.1)
    have one (R : T) : ∃ y ∈ M, R.val (AtTwo y b) := by
      let F := fun u v : Unit → X => R.val (Sum.elim u v)
      have fo : BinaryOver D M F := by
        have eta (v : TwoRoles → X) : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v :=
          by funext i; cases i <;> rfl
        simpa only [BinaryOver,F,eta] using larger_base R.property.1 Z.property.2
      obtain ⟨u,hu,t⟩ := sample_independent sep.2.2 fo R.property.2
      exact ⟨_,hu (),t⟩
    choose y hy hit using one
    obtain ⟨N,u,g,c,e⟩ := inner_hull D _ (Z.property.1.union (Set.countable_range y))
      el (Set.union_subset Z.property.2 (Set.range_subset_iff.mpr hy))
    refine ⟨⟨N,c,g⟩,fun _ h => u (Or.inl h),e,fun R hr t => ?_⟩
    let r : T := ⟨_,hr,t⟩
    exact ⟨y r,u (Or.inr ⟨r,rfl⟩),hit r⟩
  choose next inc elem ok using step
  let start : B := ⟨S,small,sub⟩
  let seq := fun n : ℕ => next^[n+1] start
  have succ (n) : seq (n+1) = next (seq n) := Function.iterate_succ_apply' _ _ _
  let A := fun n => (seq n).val
  have mono : Monotone A := monotone_nat_of_le_succ fun n => by
    unfold A; rw [succ]; exact inc _
  have within : (⋃ n, A n) ⊆ M := Set.iUnion_subset fun n => (seq n).property.2
  have base : ElementaryBase D (⋃ n, A n) :=
    elementary_union mono fun n => by
      unfold A seq
      rw [Function.iterate_succ_apply']
      exact elem _
  refine ⟨_,fun _ h => Set.mem_iUnion.mpr ⟨0,inc start h⟩,within,
    Set.countable_iUnion (fun n => (seq n).property.1),base,
    fun h => sep.1 (within h),fun h => sep.2.1 (within h),pair_by_witness base ?_⟩
  rintro R ⟨P,_,p,m,hm,eq⟩ t
  obtain ⟨n,u⟩ := union_bound mono (f := fun i : Σ j, ↥(m j) => i.2.val)
    (fun i => hm i.1 i.2.property)
  obtain ⟨y,g,h⟩ := ok (seq n) R ⟨P,inferInstance,p,m,fun j x hx => u ⟨j,x,hx⟩,eq⟩ t
  exact ⟨y,Set.mem_iUnion.mpr ⟨n+1,by unfold A; rw [succ]; exact g⟩,h⟩

end SparseFO
