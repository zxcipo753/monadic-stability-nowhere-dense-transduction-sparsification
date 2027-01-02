module
public import SparseFO.Images
public import Mathlib.Tactic.DeriveCountable
public import Mathlib.Data.Set.Countable

@[expose] public section
open Finset
open scoped Classical
namespace SparseFO

inductive TestTree (A : Type) where
  | atom (a : A)
  | top
  | neg (p : TestTree A)
  | conj (p q : TestTree A)
  | bind (n : ℕ) (p : TestTree A)
  deriving Countable

abbrev LeafData (L : ℕ → Type) (Y : Type) :=
  (ℕ × ℕ) ⊕ (Σ k, L k × (Fin k → ℕ)) ⊕ (ℕ × Y)

variable {L : ℕ → Type} {X I J P : Type} {D : StructureOn L X} {M : Set X}

def EnvAdd {n : ℕ} (x : Fin n → X) (v : ℕ → X) (i : ℕ) :=
  if h : i < n then x ⟨i,h⟩ else v (i-n)

def TreeTruth (D : StructureOn L X) (M : Set X) :
    TestTree (LeafData L ↥M) → (ℕ → X) → Prop
  | .atom (.inl (i,j)),v => v i = v j
  | .atom (.inr (.inl ⟨k,r,t⟩)),v => D k r (v ∘ t)
  | .atom (.inr (.inr (i,m))),v => v i = m.val
  | .top,_ => True
  | .neg p,v => ¬ TreeTruth D M p v
  | .conj p q,v => TreeTruth D M p v ∧ TreeTruth D M q v
  | .bind n p,v => ∃ x : Fin n → X, TreeTruth D M p (EnvAdd x v)

theorem tree_all [Finite I] (R : I → (ℕ → X) → Prop)
    (h : ∀ i, ∃ p, ∀ v, TreeTruth D M p v ↔ R i v) :
    ∃ p, ∀ v, TreeTruth D M p v ↔ ∀ i, R i v := by
  let _ := Fintype.ofFinite I
  suffices aux : ∀ t : Finset I, ∃ p, ∀ v, TreeTruth D M p v ↔ ∀ i ∈ t, R i v by
    simpa using aux univ
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨.top,by simp [TreeTruth]⟩
  | @insert i t _ ih =>
    obtain ⟨p,e⟩ := h i
    obtain ⟨q,g⟩ := ih
    exact ⟨.conj p q,by simp [TreeTruth,e,g]⟩

theorem normalize_over (D : StructureOn L X) (p : RealFO L P I) (m : P → Finset X)
    (hm : ∀ i, ↑(m i) ⊆ M) (f : I → ℕ) :
    ∃ q, ∀ v, TreeTruth D M q v ↔ RealSat D p m (v ∘ f) := by
  induction p with
  | eq i j => exact ⟨.atom (.inl (f i,f j)),fun _ => Iff.rfl⟩
  | atom r t => exact ⟨.atom (.inr (.inl ⟨_,r,f ∘ t⟩)),fun _ => Iff.rfl⟩
  | mark i j =>
    obtain ⟨q,e⟩ := tree_all (D := D) (M := M) (fun x : ↥(m i) => fun v => v (f j) ≠ x.val)
      (fun x => ⟨.neg (.atom (.inr (.inr (f j,⟨x.val,hm i x.property⟩)))),fun _ => Iff.rfl⟩)
    refine ⟨.neg q,fun v => ?_⟩
    simp [TreeTruth,e,RealSat]
  | neg p ih =>
    obtain ⟨q,e⟩ := ih m hm f
    exact ⟨.neg q,fun v => not_congr (e v)⟩
  | conj p q ih jh =>
    obtain ⟨u,e⟩ := ih m hm f
    obtain ⟨v,g⟩ := jh m hm f
    exact ⟨.conj u v,fun w => and_congr (e w) (g w)⟩
  | allOf p ih =>
    exact tree_all (fun i v => RealSat D (p i) m (v ∘ f)) (fun i => ih i m hm f)
  | subst g h p ih => exact ih (m ∘ g) (fun i => hm (g i)) (f ∘ h)
  | @ex P I J _ p ih =>
    let _ := Fintype.ofFinite J
    let n := Fintype.card J
    let e := Fintype.equivFin J
    let g := Sum.elim (fun j => (e j).val) (fun i => n + f i)
    obtain ⟨q,eq⟩ := ih m hm g
    refine ⟨.bind n q,fun v => ?_⟩
    have same (x : Fin n → X) : EnvAdd x v ∘ g = Sum.elim (x ∘ e) (v ∘ f) := by
      funext i
      rcases i with j|i
      · simp [EnvAdd,g,show (e j).val < n from (e j).isLt]
      simp [EnvAdd,g]
    simp only [TreeTruth,eq,same,RealSat]
    constructor
    · rintro ⟨x,h⟩
      exact ⟨_,h⟩
    rintro ⟨x,h⟩
    exact ⟨x ∘ e.symm,by simpa [Function.comp_assoc] using h⟩

variable [∀ n, Countable (L n)] [Nonempty X]

theorem countable_over [Finite I] (D : StructureOn L X) (M : Set X) (h : M.Countable) :
    {R : (I → X) → Prop | Over D M R}.Countable := by
  let _ : Countable ↥M := h
  let _ := Fintype.ofFinite I
  let e := Fintype.equivFin I
  let n := Fintype.card I
  let v := fun a : I → X => EnvAdd (n := n) (a ∘ e.symm) (fun _ => Classical.ofNonempty)
  apply (Set.countable_range (fun p => fun a => TreeTruth D M p (v a))).mono
  rintro R ⟨P,_,p,m,hm,g⟩
  obtain ⟨q,eq⟩ := normalize_over D p m hm (fun i => (e i).val)
  refine ⟨q,funext fun a => propext ?_⟩
  have same : v a ∘ (fun i => (e i).val) = a := by
    funext i
    simp [v,EnvAdd,show (e i).val < n from (e i).isLt]
  exact (eq _).trans (by rw [same,g])

def HullStep (D : StructureOn L X) (B M : Set X) :=
  {x | ∃ n, ∃ R : (Fin n → X) → Prop, Over D M R ∧
    ∃ h : ∃ a, InBase B a ∧ R a, ∃ i, Classical.choose h i = x} ∪ M

theorem step_small (D : StructureOn L X) (B : Set X) (h : M.Countable) : (HullStep D B M).Countable := by
  apply Set.Countable.union _ h
  let T := fun n => {R : (Fin n → X) → Prop // Over D M R}
  let _ : ∀ n, Countable (T n) := fun _ => countable_over D M h
  let A := Σ n, Σ R : T n, (PLift (∃ a, InBase B a ∧ R.val a)) × Fin n
  apply (Set.countable_range (fun t : A => Classical.choose t.2.2.1.down t.2.2.2)).mono
  rintro x ⟨n,R,hr,g,i,rfl⟩
  exact ⟨⟨n,⟨R,hr⟩,⟨g⟩,i⟩,rfl⟩

omit [∀ n, Countable (L n)] [Nonempty X] in
theorem larger_base {B : Set X} {R : (I → X) → Prop} (h : Over D M R) (sub : M ⊆ B) :
    Over D B R := by
  obtain ⟨P,_,p,m,hm,e⟩ := h
  exact ⟨P,inferInstance,p,m,fun i => (hm i).trans sub,e⟩

theorem inner_hull (D : StructureOn L X) (M : Set X) (h : M.Countable)
    {B : Set X} (el : ElementaryBase D B) (sub : M ⊆ B) :
    ∃ S, M ⊆ S ∧ S ⊆ B ∧ S.Countable ∧ ElementaryBase D S := by
  let seq := fun n : ℕ => (HullStep D B)^[n] M
  have succ (n) : seq (n+1) = HullStep D B (seq n) := Function.iterate_succ_apply' _ _ _
  have mono : Monotone seq := monotone_nat_of_le_succ fun n => by
    rw [succ]
    exact fun _ g => Or.inr g
  have cnt (n) : (seq n).Countable := by
    induction n with
    | zero => exact h
    | succ n ih => rw [succ]; exact step_small D B ih
  have within (n) : seq n ⊆ B := by
    induction n with
    | zero => exact sub
    | succ n ih =>
      rw [succ]
      rintro x (⟨_,_,_,p,i,rfl⟩|old)
      · exact (Classical.choose_spec p).1 i
      exact ih old
  refine ⟨⋃ n, seq n,fun x hx => Set.mem_iUnion.mpr ⟨0,hx⟩,Set.iUnion_subset within,
    Set.countable_iUnion cnt,?_⟩
  rintro I _ R ⟨P,_,p,m,hm,eq⟩ ⟨a,ha⟩
  let _ := Fintype.ofFinite P
  let _ := Fintype.ofFinite I
  let e := Fintype.equivFin I
  let A := Σ i, ↥(m i)
  have each (j : A) : ∃ n, j.2.val ∈ seq n := Set.mem_iUnion.mp (hm j.1 j.2.property)
  choose loc hit using each
  let n := univ.sup loc
  have sub (i) : ↑(m i) ⊆ seq n :=
    fun x hx => mono (le_sup (f := loc) (mem_univ (⟨i,x,hx⟩ : A))) (hit _)
  have hr : Over D (seq n) R := ⟨P,inferInstance,p,m,sub,eq⟩
  let F := fun x => R (x ∘ e)
  have ex : ∃ x, F x := ⟨a ∘ e.symm,by simpa [F,Function.comp_assoc] using ha⟩
  have existsB := el _ F (larger_base (over_pre hr e) (within n)) ex
  refine ⟨Classical.choose existsB ∘ e,fun i => Set.mem_iUnion.mpr ⟨n+1,?_⟩,
    (Classical.choose_spec existsB).2⟩
  rw [succ]
  exact Or.inl ⟨_,F,over_pre hr e,existsB,e i,rfl⟩

theorem small_hull (D : StructureOn L X) (M : Set X) (h : M.Countable) :
    ∃ S, M ⊆ S ∧ S.Countable ∧ ElementaryBase D S := by
  have top : ElementaryBase D Set.univ := by
    rintro _ _ _ _ ⟨a,ha⟩
    exact ⟨a,fun _ => trivial,ha⟩
  obtain ⟨S,g,_,h,t⟩ := inner_hull D M h top (Set.subset_univ _)
  exact ⟨S,g,h,t⟩

end SparseFO
