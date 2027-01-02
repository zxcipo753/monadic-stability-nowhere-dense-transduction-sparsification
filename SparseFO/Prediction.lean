module
public import SparseFO.PointLimits

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO

variable {L T : ℕ → Type} {U B I : Type} {o : Observation L T U B I} {K : Structures L}
  [Fintype I]

noncomputable def TruthVector (t : Finset (NumberedQuery T I)) (v : ↥t → Prop) : Bare T I :=
  .allOf (fun q : ↥t => if v q then FinTest q.val else .neg (FinTest q.val))

theorem vector_truth (s : Sample o K) (t : Finset (NumberedQuery T I)) (v : ↥t → Prop) :
    Expressed (ExpansionOf o s.full) (TruthVector t v) s.x ↔ ∀ q : ↥t, ReadTest s q.val ↔ v q := by
  refine forall_congr' fun q : ↥t => ?_
  by_cases h : v q <;> simp [h,ReadTest,Expressed,Interp,Relative,RealSat]

theorem truth_table (e : Finset (ExceptionCode K I)) (t : Finset (NumberedQuery T I))
    (fix : ∀ a b : Sample o K, AvoidAt a e → AvoidAt b e →
      (∀ i ∈ t, ReadTest a i ↔ ReadTest b i) → (AnswerAt a ↔ AnswerAt b)) :
    ∃ Q : Bare T I, ∀ a : Sample o K, AvoidAt a e →
      (AnswerAt a ↔ Expressed (ExpansionOf o a.full) Q a.x) := by
  let good := fun v : ↥t → Prop => ∃ a : Sample o K,
    AvoidAt a e ∧ AnswerAt a ∧ ∀ q : ↥t, ReadTest a q.val ↔ v q
  let Q : Bare T I := .neg (.allOf (fun v : Subtype good => .neg (TruthVector t v.val)))
  refine ⟨Q,fun a ha => ?_⟩
  change AnswerAt a ↔ ¬ ∀ v : Subtype good,
    ¬ Expressed (ExpansionOf o a.full) (TruthVector t v.val) a.x
  constructor
  · intro h no
    exact no ⟨fun q => ReadTest a q.val,a,ha,h,fun _ => Iff.rfl⟩
      ((vector_truth _ _ _).mpr fun _ => Iff.rfl)
  intro h
  obtain ⟨v,hv⟩ := not_forall.mp h
  have eq := (vector_truth _ _ _).mp (not_not.mp hv)
  obtain ⟨b,hb,y,g⟩ := v.property
  exact (fix a b ha hb fun q m => (eq ⟨q,m⟩).trans (g ⟨q,m⟩).symm).mpr y

variable [DecidableEq I] [Nontrivial I] [Finite B] [∀ n, Countable (L n)]

theorem finite_separation (closed : LimitClosed K)
    (ok : ∀ (X : Type) (D : StructureOn L X), K X D → Admissible o D) :
    ∃ e : Finset (ExceptionCode K I), ∃ t : Finset (NumberedQuery T I),
    ∀ a b : Sample o K, AvoidAt a e → AvoidAt b e →
      (∀ i ∈ t, ReadTest a i ↔ ReadTest b i) → (AnswerAt a ↔ AnswerAt b) := by
  by_contra fail
  let A := Finset (ExceptionCode K I) × Finset (NumberedQuery T I)
  have pair (k : A) : ∃ a b : Sample o K, AvoidAt a k.1 ∧ AvoidAt b k.1 ∧
      (∀ i ∈ k.2, ReadTest a i ↔ ReadTest b i) ∧ AnswerAt a ∧ ¬ AnswerAt b := by
    by_contra none
    exact fail ⟨k.1,k.2,fun a b f g h =>
      ⟨fun x => Classical.byContradiction fun y => none ⟨a,b,f,g,h,x,y⟩,
       fun y => Classical.byContradiction fun x =>
        none ⟨b,a,g,f,fun i hi => (h i hi).symm,y,x⟩⟩⟩
  choose a b f g h x y using pair
  let u := Ultrafilter.of (atTop : Filter A)
  obtain ⟨m,me,mt,mr⟩ := sample_limit closed u a
  obtain ⟨l,le,lt',lr⟩ := sample_limit closed u b
  have high (k : A) : ∀ᶠ t in (u : Filter A), k ≤ t :=
    (eventually_ge_atTop k).filter_mono (Ultrafilter.of_le _)
  have free (j : ExceptionCode K I) : ∀ᶠ t in (u : Filter A), j ∈ t.1 :=
    (high ({j},∅)).mono fun _ e => e.1 (mem_singleton_self _)
  have left : AllFree K m.full m.x := avoid_all fun j bad =>
    (mean_neg u _).mp ((free j).mono fun k hk => f k j hk) ((me _).mp bad)
  have right : AllFree K l.full l.x := avoid_all fun j bad =>
    (mean_neg u _).mp ((free j).mono fun k hk => g k j hk) ((le _).mp bad)
  have same (i) : ReadTest m i ↔ ReadTest l i := by
    rw [mt,lt']
    exact eventually_congr ((high (∅,{i})).mono fun k e => h k i (e.2 (mem_singleton_self _)))
  have pub (s : Sample o K) : InBase (Public o s.full) s.x := fun i =>
    ((ok _ _ s.mem).2 .self).publicRole i _ (s.role i)
  have result := agreement (ok _ _ m.mem) (ok _ _ l.mem) m.role l.role left right
    (visible_all (pub m) (pub l) same)
  exact (mean_neg u _).mp (Eventually.of_forall y) (lr.mp (result.mp (mr.mpr (Eventually.of_forall x))))

theorem finite_prediction (closed : LimitClosed K)
    (charts : ∀ (X : Type) (D : StructureOn L X), K X D → ChartModels D)
    (records : ∀ (X : Type) (D : StructureOn L X), K X D → Encodes o D) :
    ∃ e : Finset (ExceptionCode K I), ∃ Q : Bare T I, ∀ (X : Type) (D : StructureOn L X),
      K X D → ∀ x, OnRoles o D x → (∀ j ∈ e, ¬ Exceptional D x j) →
        (Interp D o.relation x ↔ Expressed (ExpansionOf o D) Q x) := by
  have ok (X : Type) (D : StructureOn L X) (h : K X D) : Admissible o D :=
    ⟨chart_theory (charts X D h),fun g => records _ _ (limit_enlargement closed h g)⟩
  obtain ⟨e,t,f⟩ := finite_separation closed ok
  obtain ⟨Q,q⟩ := truth_table e t f
  exact ⟨e,Q,fun X D h x a => q ⟨X,D,h,x,a⟩⟩

end SparseFO
