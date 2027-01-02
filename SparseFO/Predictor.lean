module
public import SparseFO.Refutation
public import SparseFO.Graph

@[expose] public section
open Filter Finset
open scoped Classical
namespace SparseFO

structure Realization (T : ℕ → Option FormulaCode) where
  carrier : Type
  data : CountModel carrier
  models : ∀ i p, T i = some p → CodeSat data p []

variable {T : ℕ → Option FormulaCode} {I J U B N X : Type} {n : ℕ}

def TrueAt (d : Realization T) (p : FormulaCode) := CodeSat d.data p []

/-- Compactness with a prescribed limit for every sentence, including
sentences using names from a pointed structure. -/
theorem sentence_limit (u : Ultrafilter I) (d : I → Realization T) :
    ∃ m : Realization T, ∀ p, TrueAt m p ↔ Mean u (fun i => TrueAt (d i) p) := by
  let e := fun i => ModelBits (d i).data
  have ok : SatisfiesGround T (BitLimit u e) := fun j =>
    (limit_bits u e _).mpr (Eventually.of_forall fun i => model_ground _ (d i).models j)
  refine ⟨⟨TermClass ok,TermModel ok,?_⟩,?_⟩
  · intro i p hp
    apply (truth_ground ok p []).mp
    have yes := ok (.input i)
    rw [GroundTest,hp] at yes
    exact yes
  intro p
  apply (truth_ground ok p []).symm.trans
  apply (limit_bits u e (.atom (.sat p []))).trans
  exact mean_congr u fun i => value_sat (d i).data p []

def Avoids (d : Realization T) (E : J → FormulaCode) (s : Finset J) :=
  ∀ j ∈ s, ¬ TrueAt d (E j)

theorem finite_predictor_tests (E : J → FormulaCode) (V : I → FormulaCode) (r : FormulaCode)
    (agreement : ∀ a b : Realization T, (∀ j, ¬ TrueAt a (E j)) → (∀ j, ¬ TrueAt b (E j)) →
      (∀ i, TrueAt a (V i) ↔ TrueAt b (V i)) → (TrueAt a r ↔ TrueAt b r)) :
    ∃ s : Finset J, ∃ t : Finset I, ∀ a b : Realization T, Avoids a E s → Avoids b E s →
      (∀ i ∈ t, TrueAt a (V i) ↔ TrueAt b (V i)) → (TrueAt a r ↔ TrueAt b r) := by
  by_contra fail
  let K := Finset J × Finset I
  have pair (k : K) : ∃ a b : Realization T, Avoids a E k.1 ∧ Avoids b E k.1 ∧
      (∀ i ∈ k.2, TrueAt a (V i) ↔ TrueAt b (V i)) ∧ TrueAt a r ∧ ¬ TrueAt b r := by
    by_contra none
    exact fail ⟨k.1,k.2,fun a b f g h =>
      ⟨fun x => Classical.byContradiction fun y => none ⟨a,b,f,g,h,x,y⟩,
       fun y => Classical.byContradiction fun x =>
        none ⟨b,a,g,f,fun i hi => (h i hi).symm,y,x⟩⟩⟩
  choose a b f g h x y using pair
  let u := Ultrafilter.of (atTop : Filter K)
  obtain ⟨m,hm⟩ := sentence_limit u a
  obtain ⟨l,hl⟩ := sentence_limit u b
  have high (k : K) : ∀ᶠ t in (u : Filter K), k ≤ t :=
    (eventually_ge_atTop k).filter_mono (Ultrafilter.of_le _)
  have free (j : J) : ∀ᶠ t in (u : Filter K), j ∈ t.1 :=
    (high ({j},∅)).mono fun _ e => e.1 (mem_singleton_self _)
  have left (j) : ¬ TrueAt m (E j) := fun bad =>
    (mean_neg u _).mp ((free j).mono fun k hk => f k j hk) ((hm _).mp bad)
  have right (j) : ¬ TrueAt l (E j) := fun bad =>
    (mean_neg u _).mp ((free j).mono fun k hk => g k j hk) ((hl _).mp bad)
  have same (i) : TrueAt m (V i) ↔ TrueAt l (V i) := by
    rw [hm,hl]
    exact eventually_congr ((high (∅,{i})).mono fun k e => h k i (e.2 (mem_singleton_self _)))
  exact (mean_neg u _).mp (Eventually.of_forall y) ((hl r).mp
    ((agreement m l left right same).mp ((hm r).mpr (Eventually.of_forall x))))

def Conjoin (f : I → Sentence U B N n) : List I → Sentence U B N n
  | [] => .neg (.ex (.neg (.eq 0 0)))
  | i::l => .conj (f i) (Conjoin f l)

theorem conjoin_sat (D : Facts U B N X) (v : Fin n → X) (f : I → Sentence U B N n)
    (l : List I) : Sat D (Conjoin f l) v ↔ ∀ i ∈ l, Sat D (f i) v := by
  induction l with
  | nil => simp [Conjoin,Sat]
  | cons a l ih => simp [Conjoin,Sat,ih]

structure PointedFacts (U B N : Type) (n : ℕ) where
  carrier : Type
  data : Facts U B N carrier
  point : Fin n → carrier

def PointReads (A : PointedFacts U B N n) (p : Sentence U B N n) := Sat A.data p A.point

noncomputable def VectorSentence (V : I → Sentence U B N n) (t s : Finset I) :=
  Conjoin (fun i => if i ∈ s then V i else .neg (V i)) t.toList

theorem vector_sat (a : PointedFacts U B N n) (V : I → Sentence U B N n) (t s : Finset I) :
    PointReads a (VectorSentence V t s) ↔ ∀ i ∈ t, PointReads a (V i) ↔ i ∈ s := by
  simp only [PointReads,VectorSentence,conjoin_sat,mem_toList]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  by_cases h : i ∈ s <;> simp [h,Sat]

/-- Finite disjunction of the realized positive answer vectors. -/
theorem visible_predictor (E : J → FormulaCode) (r : FormulaCode)
    (view : Realization T → PointedFacts U B N n)
    (translate : Sentence U B N n → FormulaCode)
    (correct : ∀ d p, TrueAt d (translate p) ↔ PointReads (view d) p)
    (agreement : ∀ a b : Realization T, (∀ j, ¬ TrueAt a (E j)) → (∀ j, ¬ TrueAt b (E j)) →
      (∀ p, PointReads (view a) p ↔ PointReads (view b) p) → (TrueAt a r ↔ TrueAt b r)) :
    ∃ s : Finset J, ∃ q : Sentence U B N n,
      ∀ a : Realization T, Avoids a E s → (TrueAt a r ↔ PointReads (view a) q) := by
  classical
  obtain ⟨s,t,h⟩ := finite_predictor_tests E translate r
    (fun a b f g w => agreement a b f g fun p =>
      (correct a p).symm.trans ((w p).trans (correct b p)))
  let pattern := fun d => t.filter (PointReads (view d))
  let keep := t.powerset.filter fun u => ∃ d, Avoids d E s ∧ TrueAt d r ∧ pattern d = u
  let vec := VectorSentence (id : Sentence U B N n → _) t
  let q := Sentence.neg (Conjoin (fun u => Sentence.neg (vec u)) keep.toList)
  refine ⟨s,q,fun a f => ?_⟩
  have test : PointReads (view a) q ↔ ∃ u ∈ keep, PointReads (view a) (vec u) := by
    simp [PointReads,q,Sat,conjoin_sat]
  rw [test]
  constructor
  · intro hit
    refine ⟨pattern a,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),a,f,hit,rfl⟩,
      (vector_sat _ _ _ _).mpr ?_⟩
    intro p hp
    simp [pattern,hp]
  rintro ⟨u,hu,v⟩
  obtain ⟨b,g,yes,eq⟩ := (mem_filter.mp hu).2
  apply (h a b f g _).mpr yes
  intro p hp
  rw [correct,correct]
  have e := (vector_sat _ _ _ _).mp v p hp
  rw [← eq] at e
  simpa [pattern,hp] using e

end SparseFO
