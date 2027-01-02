module
public import SparseFO.Carriers

@[expose] public section
open Finset
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {W X Y Z I J : Type} {D : StructureOn L W} {M : Set W}
  {K : Structures L} {C : Chart D M X} {E : Chart D M Y} {x : X} {y : Y}

def Covered (C : Chart D M X) (x : X) := x ∉ Resident C → ∃ u, Supports C x u

def RealChart (D : StructureOn L W) (M : Set W) : Chart D M W where
  slot := Unit
  read a := a ()
  onto x := ⟨Point x,rfl⟩
  kernel := ⟨Empty,inferInstance,.eq (.inl ()) (.inr ()),Empty.elim,fun z => z.elim,fun _ => Iff.rfl⟩

theorem real_covered (D : StructureOn L W) (M : Set W) (z : W) : Covered (RealChart D M) z := by
  intro hz
  have out : z ∉ M := fun h => hz ⟨Point z,fun _ => h,rfl⟩
  exact ⟨⟨z,out⟩,⟨Unit,Point z,(RealChart D M).read,(RealChart D M).kernel,rfl⟩,
    fun _ _ => outside_dependent out⟩

theorem covered_name (low : SingletonBounds K) (mem : K W D) (el : ElementaryBase D M)
    (h : Covered C x) :
    ∃ d : Naming C x, ∀ i, ∀ hi : d.args i ∉ M, x ∉ Resident C ∧ Supports C x ⟨_,hi⟩ := by
  by_cases hx : x ∈ Resident C
  · obtain ⟨a,ha,e⟩ := hx
    exact ⟨⟨C.slot,a,C.read,C.kernel,e⟩,fun i hi => (hi (ha i)).elim⟩
  obtain ⟨u,d,c⟩ := h hx
  exact ⟨d,fun i hi => ⟨hx,supports_congr low mem el ⟨d,c⟩ (c i hi)⟩⟩

theorem image_covered (el : ElementaryBase D M) (h : Covered C x)
    {R : X → Y → Prop} (hr : ReadsTwo C E R) (isolated : ∀ z, R x z ↔ y = z) :
    Covered E y := by
  intro out
  have step (p : Naming C x) :
      ∃ f : (p.slot → W) → Y, Spells E f ∧ f p.args = y := by
    apply isolate_name el (R := fun v z => R (p.value v) z)
      (spelling_change (R := fun w b => R w (E.read b)) p.spells hr)
    simpa only [p.gives] using isolated
  have hx : x ∉ Resident C := by
    rintro ⟨a,ha,e⟩
    obtain ⟨f,hf,rfl⟩ := step ⟨C.slot,a,C.read,C.kernel,e⟩
    exact out (spelling_base el hf ha)
  obtain ⟨u,p,hp⟩ := h hx
  obtain ⟨f,hf,g⟩ := step p
  exact ⟨u,⟨p.slot,p.args,f,hf,g⟩,hp⟩

theorem pair_covered (low : SingletonBounds K) (mem : K W D) (el : ElementaryBase D M)
    (h : Covered C x) (k : Covered E y) {R : X → Y → Prop} (hr : ReadsTwo C E R)
    (yes : R x y) {s : ℕ} (small : ¬ RectangleOf R s) :
    Covered (PairChart C E) (x,y) := by
  obtain ⟨p,hp⟩ := covered_name low mem el h
  obtain ⟨q,hq⟩ := covered_name low mem el k
  let a := Sum.elim p.args q.args
  let f := fun v : p.slot ⊕ q.slot → W => (p.value (v ∘ Sum.inl),q.value (v ∘ Sum.inr))
  have hf : Spells (PairChart C E) f := pair_spelling p.spells q.spells
  have e : f a = (x,y) := Prod.ext p.gives q.gives
  intro out
  have cross (i j) (hi : p.args i ∉ M) (hj : q.args j ∉ M) :
      Depends D M ⟨_,hi⟩ ⟨_,hj⟩ := by
    by_contra bad
    have ind := different_independent low mem el (hp i hi).2 (hq j hj).2 bad
    exact small (image_rectangle ind (hp i hi).1 (hq j hj).1 hr yes s)
  have outside : ∃ i, a i ∉ M := by
    by_contra! base
    exact out (e ▸ spelling_base el hf base)
  obtain ⟨i,hi⟩ := outside
  refine ⟨⟨_,hi⟩,⟨_,a,f,hf,e⟩,fun j hj => ?_⟩
  rcases i with i|i <;> rcases j with j|j
  · exact support_unique low mem el (hp i hi).2 (hp j hj).2 (hp i hi).1
  · exact cross i j hi hj
  · exact (dependence_equivalence low mem el).symm (cross j i hj hi)
  exact support_unique low mem el (hq i hi).2 (hq j hj).2 (hq i hi).1

def BundleName [Finite I] {B : I → Type} {H : ∀ i, Chart D M (B i)} {v : ∀ i, B i}
    (p : ∀ i, Naming (H i) (v i)) : Naming (TupleChart H) v where
  slot := Σ i, (p i).slot
  args j := (p j.1).args j.2
  value w i := (p i).value (fun j => w ⟨i,j⟩)
  spells := tuple_spelling (H := fun i => (p i).slot) (u := fun i => (p i).value)
    (fun i => (p i).spells)
  gives := funext fun i => (p i).gives

theorem numbered_name (el : ElementaryBase D M) (d : Naming C x) :
    ∃ a : DefinitionAt D M (Resident C) x, Spells C a.value ∧ ∀ i, ∃ j, a.args i = d.args j := by
  let _ := Fintype.ofFinite d.slot
  let e := Fintype.equivFin d.slot
  let f := fun v => d.value (v ∘ e)
  have hf : Spells C f := spelling_pre d.spells e
  have hit : f (d.args ∘ e.symm) = x := by simp [f,Function.comp_assoc,d.gives]
  exact ⟨⟨_,d.args ∘ e.symm,f,hit,fun _ => spelling_base el hf,fun _ => spelling_fiber hf⟩,
    hf,fun i => ⟨e.symm i,rfl⟩⟩

variable {k t : ℕ}

def Recovered (t : ℕ) (R : (Fin k → X) → Y → Prop) :=
  ∀ (s : Finset (Fin k)), s.card = t → ∀ a b u v, R a u → R b v → (∀ i ∈ s, a i = b i) → u = v

/-- Existentially complete a chosen sublist, with no Skolem map for the
other positions. The only hypothesis about the relation is recovery. -/
theorem sublist_naming (el : ElementaryBase D M) {v : Fin k → X} {R : (Fin k → X) → Y → Prop}
    (hr : ReadsTwo (TupleChart fun _ => C) E R) (yes : R v y) (recov : Recovered t R)
    (s : Finset (Fin k)) (sz : s.card = t) (p : ∀ i, Naming C (v i)) :
    ∃ d : Naming E y, ∀ j, ∃ i ∈ s, ∃ l, d.args j = (p i).args l := by
  let H := TupleChart (fun _ : Fin k => C)
  let A := Σ i : ↥s, (p i.val).slot
  let a : A → W := fun j => (p j.1.val).args j.2
  let vAt := fun (u : A → W) (i : ↥s) => (p i.val).value (fun j => u ⟨i,j⟩)
  let G := fun (u : A → W) z => ∃ w, R w z ∧ ∀ i : ↥s, vAt u i = w i.val
  have single (z) : G a z ↔ y = z := by
    constructor
    · rintro ⟨w,e,g⟩
      exact recov s sz _ _ _ _ yes e fun i hi => (p i).gives.symm.trans (g ⟨i,hi⟩)
    rintro rfl
    exact ⟨v,yes,fun i => (p i.val).gives⟩
  have defn : BinaryOver D M (fun u b => G u (E.read b)) := by
    let B := H.slot ⊕ (A ⊕ E.slot)
    let h : H.slot → B := Sum.inl
    let e : E.slot → B := fun j => .inr (.inr j)
    let j := fun (i : ↥s) (l : (p i.val).slot) => (Sum.inr (Sum.inl (⟨i,l⟩ : A)) : B)
    let m := fun (i : ↥s) (l : C.slot) => (Sum.inl (⟨i.val,l⟩ : H.slot) : B)
    apply over_congr (over_ex (over_and (over_slice hr h e)
      (over_all fun i => over_slice (p i.val).spells (j i) (m i))))
    intro u
    constructor
    · rintro ⟨z,g⟩
      exact ⟨H.read z,g⟩
    rintro ⟨w,g⟩
    obtain ⟨z,rfl⟩ := H.onto w
    exact ⟨z,g⟩
  obtain ⟨f,hf,e⟩ := isolate_name (R := G) el defn single
  exact ⟨⟨A,a,f,hf,e⟩,fun j => ⟨j.1.val,j.1.property,j.2,rfl⟩⟩


theorem list_covered (low : SingletonBounds K) (mem : K W D) (el : ElementaryBase D M)
    {v : Fin k → X} {R : (Fin k → X) → Y → Prop} (h : ∀ i, Covered C (v i))
    (hr : ReadsTwo (TupleChart fun _ => C) E R) (yes : R v y) (recov : Recovered t R)
    (big : 2*t ≤ k+1) : Covered E y := by
  intro out
  choose p hp using fun i => covered_name low mem el (h i)
  obtain ⟨w,ew⟩ := E.onto y
  obtain ⟨a,ha,_⟩ := numbered_name el (show Naming E y from ⟨E.slot,w,E.read,E.kernel,ew⟩)
  have choose_label (i) : ∃ z : W, ∀ j, (p i).args j ∉ M →
      z ∉ M ∧ SameComponent D M ((p i).args j) z := by
    by_cases exists_out : ∃ l, (p i).args l ∉ M
    · obtain ⟨l,hl⟩ := exists_out
      exact ⟨_,fun j hj => ⟨hl,support_unique low mem el (hp i j hj).2
        (hp i l hl).2 (hp i j hj).1⟩⟩
    have some : ∃ j, a.args j ∉ M := by
      by_contra! all
      exact out (a.gives ▸ a.base _ all)
    obtain ⟨j,_⟩ := some
    exact ⟨a.args j,fun l hl => (exists_out ⟨l,hl⟩).elim⟩
  choose labels hl using choose_label
  suffices loc : ∃ z, a.value z = y ∧ ∃ u, u ∉ M ∧
      ∀ j, z j ∉ M → SameComponent D M u (z j) by
    obtain ⟨z,e,u,hu,g⟩ := loc
    exact ⟨⟨u,hu⟩,⟨_,z,a.value,ha,e⟩,g⟩
  apply list_support low mem el out big labels a
  intro s hs
  obtain ⟨d,hd⟩ := sublist_naming el hr yes recov s hs p
  obtain ⟨b,hb,idx⟩ := numbered_name el d
  refine ⟨b,spelling_eq ha hb,fun j hj => ?_⟩
  obtain ⟨r,er⟩ := idx j
  obtain ⟨i,hi,l,eq⟩ := hd r
  rw [er,eq] at hj ⊢
  exact ⟨i,hi,hl i l hj⟩

/-- Derivations of presentations of individual points. The list rule
quantifies over all competing presentations, not just a chosen section. -/
inductive AllowedPoint (D : StructureOn L W) (M : Set W) :
    {X : Type} → Chart D M X → X → Prop where
  | real (z : W) : AllowedPoint D M (RealChart D M) z
  | image {X Y : Type} {C : Chart D M X} {E : Chart D M Y} {x : X} {y : Y}
      {R : X → Y → Prop} : AllowedPoint D M C x → ReadsTwo C E R →
      (∀ z, R x z ↔ y = z) → AllowedPoint D M E y
  | pair {X Y : Type} {C : Chart D M X} {E : Chart D M Y} {x : X} {y : Y}
      {R : X → Y → Prop} {s : ℕ} : AllowedPoint D M C x → AllowedPoint D M E y → ReadsTwo C E R →
      R x y → (¬ RectangleOf R s) → AllowedPoint D M (PairChart C E) (x,y)
  | list {X Y : Type} {C : Chart D M X} {E : Chart D M Y} {k t : ℕ} {v : Fin k → X}
      {y : Y} {R : (Fin k → X) → Y → Prop} : (∀ i, AllowedPoint D M C (v i)) →
      ReadsTwo (TupleChart fun _ => C) E R → R v y → Recovered t R →
      0 < t → 2*t ≤ k+1 → AllowedPoint D M E y

theorem allowed_covered (low : SingletonBounds K) (mem : K W D) (el : ElementaryBase D M)
    (h : AllowedPoint D M C x) : Covered C x := by
  induction h with
  | real z => exact real_covered D M z
  | image _ hr g ih => exact image_covered el ih hr g
  | pair _ _ hr yes small ih jh => exact pair_covered low mem el ih jh hr yes small
  | list _ hr yes recov _ big ih => exact list_covered low mem el ih hr yes recov big

theorem allowed_support (low : SingletonBounds K) (mem : K W D) (el : ElementaryBase D M)
    (h : AllowedPoint D M C x) (hx : x ∉ Resident C) :
    ∃ u, Supports C x u ∧ ∀ v, Supports C x v ↔ Depends D M u v := by
  obtain ⟨u,g⟩ := allowed_covered low mem el h hx
  exact ⟨u,g,fun _ => ⟨fun e => support_unique low mem el g e hx,supports_congr low mem el g⟩⟩

theorem disjoint_supports [Finite I] [Finite J] (low : SingletonBounds K) (mem : K W D)
    (el : ElementaryBase D M) {A : I → Type} {B : J → Type}
    {H : ∀ i, Chart D M (A i)} {F : ∀ j, Chart D M (B j)}
    {v : ∀ i, A i} {w : ∀ j, B j}
    (left : ∀ i, AllowedPoint D M (H i) (v i)) (right : ∀ j, AllowedPoint D M (F j) (w j))
    (disjoint : ∀ i j, v i ∉ Resident (H i) → w j ∉ Resident (F j) →
      ∀ u, Supports (H i) (v i) u → ¬ Supports (F j) (w j) u) :
    ImageIndependent (TupleChart H) (TupleChart F) v w := by
  choose p hp using fun i => covered_name low mem el (allowed_covered low mem el (left i))
  choose q hq using fun j => covered_name low mem el (allowed_covered low mem el (right j))
  have h : IndependentOver D M (BundleName p).args (BundleName q).args := by
    apply cross_independence low mem el
    rintro ⟨i,a⟩ ⟨j,b⟩ hi hj dep
    exact disjoint i j (hp i a hi).1 (hq j b hj).1 _ (hp i a hi).2
      (supports_congr low mem el (hq j b hj).2 ((dependence_equivalence low mem el).symm dep))
  simpa only [(BundleName p).gives,(BundleName q).gives] using
    image_independent el (BundleName p).spells (BundleName q).spells h

end SparseFO
