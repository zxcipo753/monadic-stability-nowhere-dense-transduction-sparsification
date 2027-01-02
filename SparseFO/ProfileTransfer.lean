module
public import SparseFO.StreamsExist
public import SparseFO.Presentations

@[expose] public section
open Filter Finset
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {X Y I J : Type} {D : StructureOn L X} {M : Set X}
  {s : StreamIndex → X} {P : StreamIndex → Ultrafilter X} {p q : Ultrafilter X}

theorem over_boolean [Finite J] {R : J → (I → X) → Prop}
    (h : ∀ j, Over D M (R j)) (b : (J → Prop) → Prop) :
    Over D M (fun a => b fun j => R j a) := by
  let A := {v : J → Prop // ¬ b v}
  have bit (v : A) (j) : Over D M (fun a => R j a = v.val j) := by
    by_cases t : v.val j
    · simpa [t] using h j
    simpa [t] using over_not (h j)
  apply over_congr (over_all (fun v : A => over_not (over_all (bit v))))
  intro a
  constructor
  · intro g
    by_contra bad
    exact g ⟨_,bad⟩ fun _ => rfl
  intro ok v e
  exact v.property ((funext e : (fun j => R j a) = v.val) ▸ ok)

theorem over_row {R : X → Y → Prop} {C : Chart D M Y}
    (hr : ReadsTwo (RealChart D M) C R)
    {T : (I → X) → Prop} (h : RowFormula R M I T) : Over D M T := by
  induction h with
  | equal i j =>
    exact ⟨Empty,inferInstance,.eq i j,Empty.elim,fun x => x.elim,fun _ => Iff.rfl⟩
  | neg _ ih => exact over_not ih
  | @column J _ f b =>
    let F := fun (j : J) (a : C.slot ⊕ I → X) =>
      R (Sum.elim (a ∘ Sum.inr) Subtype.val (f j)) (C.read (a ∘ Sum.inl))
    have one (j) : Over D M (F j) := by
      unfold F
      cases f j with
      | inl i => exact over_slice hr (fun _ => Sum.inr i) Sum.inl
      | inr x =>
        have h : Over D M (fun v => R x.val (C.read v)) :=
          over_fix hr id (a := Point x.val) (fun _ => x.property)
        exact over_pre h Sum.inl
    apply over_congr (over_ex (over_boolean one b))
    intro v
    constructor
    · rintro ⟨u,g⟩
      exact ⟨C.read u,g⟩
    rintro ⟨z,g⟩
    obtain ⟨u,rfl⟩ := C.onto z
    exact ⟨u,g⟩

theorem axis_type (h : FullStream D M s P) (c : Bool)
    (i : ℕ) {T : X → Prop} (g : Over D M fun v : Unit → X => T (v ())) :
    T (Axis c s i) ↔ Mean (P (c,i)) T :=
  h.1.2 1 (fun _ => (c,i)) (fun _ _ _ => Subsingleton.elim ..) (fun v => T (v 0))
    (over_pre g (fun _ => 0))

theorem axis_copies (h : FullStream D M s P) (c : Bool)
    (same : ∀ i, P (c,i) = p) (out : Axis c s 0 ∉ M)
    {R : X → Y → Prop} {C : Chart D M Y} (hr : ReadsTwo (RealChart D M) C R) :
    ProductCopies R M (Axis c s) p := by
  have base := h.1.1 (c,0)
  rw [same] at base
  refine ⟨base,?_,?_,?_⟩
  · intro z hit
    obtain ⟨_,hz,rfl⟩ := (Eventually.and base hit).exists
    rename_i z
    have eq := axis_type h c 0 (T := (· = z))
      ⟨Unit,inferInstance,.mark () (),fun _ => {z},fun _ => by simpa,
        fun _ => mem_singleton⟩
    rw [same] at eq
    exact out ((eq.mpr hit).symm ▸ hz)
  · intro n f hf T t
    let a := fun j => (c,f j)
    have e := h.1.2 n a (fun _ _ e => hf (congrArg Prod.snd e)) _ (over_row hr t)
    rw [show P ∘ a = fun _ => p from funext fun _ => same _,ordered_constant] at e
    exact e
  intro n f g hf hg sep T t
  let a := fun j => (c,f j)
  let b := fun j => (c,g j)
  have ht : BinaryOver D M (fun x y => T (Sum.elim x y)) := by
    have eta (v : Fin n ⊕ Fin n → X) : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v :=
      by funext i; cases i <;> rfl
    simpa only [BinaryOver,eta] using over_row hr t
  have e := h.2 n n a b (fun _ _ e => hf (congrArg Prod.snd e))
    (fun _ _ e => hg (congrArg Prod.snd e)) (fun i j e => sep i j (congrArg Prod.snd e)) _ ht
  rw [show P ∘ a = fun _ => p from funext fun _ => same _,
    show P ∘ b = fun _ => p from funext fun _ => same _] at e
  simp only [ordered_constant] at e
  exact e

theorem role_definable {R : (I → X) → Prop} (hr : Over D M R) [DecidableEq I] [Finite I]
    (i : I) : ReadsTwo (RealChart D M) (TupleChart (fun _ : I => RealChart D M))
      (fun w x => R (Function.update x i w)) := by
  let g : I → Unit ⊕ (Σ _ : I, Unit) := fun j =>
    if j = i then .inl () else .inr ⟨j,()⟩
  apply over_congr (over_pre hr g)
  intro v
  apply iff_of_eq
  congr 1
  funext j
  by_cases e : j = i
  · subst j
    simp [g,RealChart]
    rfl
  simp [g,e,TupleChart,RealChart]

theorem axis_profile [DecidableEq I] [Finite I] (h : FullStream D M s P)
    (c : Bool) (same : ∀ i, P (c,i) = p) (out : Axis c s 0 ∉ M)
    {R : Matrix (fun _ : I => X)} (hr : Over D M R) (i : I) {k l : ℕ}
    (low : ¬ Ladder (fun w x => R (Function.update x i w)) (l+1)) (big : 2*(l^2+l) < k) :
    Function.Injective (Axis c s) ∧ ∃ a : Presentation R i k l, InBase M a.val ∧
      (∀ f : Fin k → ℕ, Function.Injective f → Function.Injective (Axis c s ∘ f) ∧
        Valid l R i (Axis c s ∘ f) ∧ Promote R i (Axis c s ∘ f) = Promote R i a.val) ∧
      ∀ t : List I, t.Nodup → i ∉ t → ∀ z : Tests R k l t,
        Rare l (fun n => Eval R z.p t (Function.update z.x i (Axis c s n)) ≠
          Eval (Promote R i a.val) z.p t z.x) :=
  stream_profiles (R := R) (axis_copies h c same out (role_definable hr i)) low big


theorem stable_real {K : Structures L} (low : SingletonBounds K) (mem : K X D) :
    StableTests D := fun _ _ _ _ _ h => real_low low mem h

theorem single_stream [Nonempty X] (stable : StableTests D) (el : ElementaryBase D M)
    (x : X) (out : x ∉ M) :
    ∃ (U : Ultrafilter (StreamIndex → X)) (p q : Ultrafilter (PowerSpace U X)),
      FullStream (PowerModel D U) (DiagonalAt U '' M) (StreamValues U) (PairFilters p q) ∧
      Axis true (StreamValues U) 0 = DiagonalAt U x ∧ Axis true (StreamValues U) 0 ∉ DiagonalAt U '' M := by
  obtain ⟨_,t⟩ := traces_exist el (Point x)
  obtain ⟨a,ha⟩ := t.1.exists
  obtain ⟨U,p,q,_,e,h,_⟩ := stream_pairs stable
    (base_independent el (a := Point (a ())) (fun _ => ha ()) (Point x))
  exact ⟨U,p,q,h,e,by unfold Axis; rw [e]; exact diag_out U out⟩

theorem pair_over [DecidableEq I] [Finite I] {R : Matrix (fun _ : I => X)} (hr : Over D M R)
    {i j : I} (ne : i ≠ j) (x : I → X) (other : ∀ a, a ≠ i → a ≠ j → x a ∈ M) :
    PairTest D M (PairEval R x i j) := by
  let B := {a : I // a ≠ i ∧ a ≠ j}
  let m := fun a : B => x a.val
  let σ : I → B ⊕ (Unit ⊕ Unit) := fun a =>
    if hi : a = i then .inr (.inl ()) else if hj : a = j then .inr (.inr ())
    else .inl ⟨a,hi,hj⟩
  apply over_congr (over_fix hr σ (a := m) (fun a => other _ a.property.1 a.property.2))
  intro v
  apply iff_of_eq
  unfold PairEval
  congr 1
  funext a
  by_cases hi : a = i
  · subst a
    simp [σ,ne]
  by_cases hj : a = j
  · subst a
    simp [σ,hi]
  simp [σ,hi,hj,m]

theorem product_board [DecidableEq I] [Finite I] {R : Matrix (fun _ : I => X)}
    (hr : Over D M R) {i j : I} (ne : i ≠ j) (x : I → X)
    (other : ∀ a, a ≠ i → a ≠ j → x a ∈ M)
    (h : FullStream D M s (PairFilters p q)) {k : ℕ} (pos : 0 < k) :
    let u := Axis false s
    let v := Axis true s
    let b := PairEval R x i j (u 0) (v 0)
    (∀ a c, PairEval R x i j (u a) (v c) = b) ∧ ∀ f g : Fin k → ℕ,
      Promote R i (u ∘ f) (Function.update x j (v 0)) = b ∧
      Promote R j (v ∘ g) (Function.update x i (u 0)) = b ∧
      Promote (Promote R j (v ∘ g)) i (u ∘ f) x = b ∧
      Promote (Promote R i (u ∘ f)) j (v ∘ g) x = b :=
  stream_board pos ne x (joint_marginals h) (R := R) (pair_over hr ne x other)

theorem stream_in_tag {c : Bool} {T : X → Prop} (h : FullStream D M s (PairFilters p q))
    (g : Over D M fun v : Unit → X => T (v ())) (yes : T (Axis c s 0)) :
    (∀ i, T (Axis c s i)) ∧ Mean (PairFilters p q (c,0)) (fun x => x ∈ M ∧ T x) := by
  have t := (axis_type h c 0 g).mp yes
  exact ⟨fun i => (axis_type h c i g).mpr t,Eventually.and (h.1.1 (c,0)) t⟩


theorem shrink_row {R : X → Y → Prop} {T : Set X} (sub : T ⊆ M)
    {F : (I → X) → Prop} (h : RowFormula R T I F) : RowFormula R M I F := by
  induction h with
  | equal i j => exact .equal i j
  | neg _ ih => exact .neg ih
  | @column J _ f b =>
    let g := Sum.map (id : I → I) (fun z : ↥T => (⟨z.val,sub z.property⟩ : ↥M)) ∘ f
    have eq (v : I → X) (j) : Sum.elim v Subtype.val (g j) = Sum.elim v Subtype.val (f j) := by
      simp only [g,Function.comp_apply]
      cases f j <;> rfl
    simpa only [eq] using RowFormula.column (R := R) g b

theorem tagged_copies {c : Bool} {T : X → Prop} (h : FullStream D M s (PairFilters p q))
    (out : Axis c s 0 ∉ M) (tag : Over D M fun v : Unit → X => T (v ()))
    (yes : T (Axis c s 0)) {R : X → Y → Prop} {C : Chart D M Y}
    (hr : ReadsTwo (RealChart D M) C R) :
    ProductCopies R {x | x ∈ M ∧ T x} (Axis c s) (PairFilters p q (c,0)) := by
  have d := axis_copies h c (p := PairFilters p q (c,0)) (fun _ => rfl) out hr
  have sub : {x | x ∈ M ∧ T x} ⊆ M := fun _ a => a.1
  exact ⟨(stream_in_tag h tag yes).2,d.free,
    fun f i _ t => d.single f i _ (shrink_row sub t),
    fun f g i j e _ t => d.joint f g i j e _ (shrink_row sub t)⟩

theorem tagged_presentation [DecidableEq I] [Finite I] {c : Bool} {T : X → Prop}
    (h : FullStream D M s (PairFilters p q)) (out : Axis c s 0 ∉ M)
    (tag : Over D M fun v : Unit → X => T (v ())) (yes : T (Axis c s 0))
    {R : Matrix (fun _ : I => X)} (hr : Over D M R) (i : I) {k l : ℕ}
    (low : ¬ Ladder (fun w x => R (Function.update x i w)) (l+1)) (big : 2*(l^2+l) < k) :
    Function.Injective (Axis c s) ∧ ∃ a : Presentation R i k l,
      (∀ j, a.val j ∈ M ∧ T (a.val j)) ∧
      (∀ f : Fin k → ℕ, Function.Injective f → Function.Injective (Axis c s ∘ f) ∧
        Valid l R i (Axis c s ∘ f) ∧ Promote R i (Axis c s ∘ f) = Promote R i a.val) ∧
      ∀ t : List I, t.Nodup → i ∉ t → ∀ z : Tests R k l t,
        Rare l (fun n => Eval R z.p t (Function.update z.x i (Axis c s n)) ≠
          Eval (Promote R i a.val) z.p t z.x) :=
  stream_profiles (R := R) (tagged_copies h out tag yes (role_definable hr i)) low big

end SparseFO
