module
public import SparseFO.Charts
public import SparseFO.Power

@[expose] public section
open Filter Finset
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {W X Y I J : Type} {D : StructureOn L W} {M : Set W}
  {K : Structures L} {C : Chart D M X} {E : Chart D M Y}
  {x : X} {y : Y} {f : (I → W) → X} {g : (J → W) → Y}
  {a : I → W} {b : J → W}

def ImageTrace (C : Chart D M X) (x : X) (P : Ultrafilter X) :=
  Mean P (· ∈ Resident C) ∧ ∀ R, ReadsOne C R → (R x ↔ Mean P R)

def ImageProduct (C : Chart D M X) (E : Chart D M Y) (x : X) (y : Y)
    (P : Ultrafilter X) (Q : Ultrafilter Y) :=
  ∀ R, ReadsTwo C E R → (R x y ↔ Mean P (fun u => Mean Q (R u)))

def ImageIndependent (C : Chart D M X) (E : Chart D M Y) (x : X) (y : Y) :=
  ∃ P Q, ImageTrace C x P ∧ ImageTrace E y Q ∧ ImageProduct C E x y P Q

theorem image_trace [Finite I] (el : ElementaryBase D M) (hf : Spells C f)
    {P : Ultrafilter (I → W)} (hp : Traces D M a P) : ImageTrace C (f a) (P.map f) := by
  constructor
  · simp only [Mean,Ultrafilter.coe_map,eventually_map]
    exact hp.1.mono fun _ => spelling_base el hf
  intro R hR
  simp only [Mean,Ultrafilter.coe_map,eventually_map]
  exact hp.2 _ (spelling_one hf hR)

theorem image_independent [Finite I] [Finite J] (el : ElementaryBase D M)
    (hf : Spells C f) (hg : Spells E g) (h : IndependentOver D M a b) :
    ImageIndependent C E (f a) (g b) := by
  obtain ⟨P,Q,hp,hq,prod⟩ := h
  refine ⟨_,_,image_trace el hf hp,image_trace el hg hq,fun R hr => ?_⟩
  simp only [Mean,Ultrafilter.coe_map,eventually_map]
  exact prod _ (spelling_test hf hg hr)

theorem image_free {P : Ultrafilter X} (hp : ImageTrace C x P)
    (out : x ∉ Resident C) (z : X) : ¬ Mean P (· = z) := by
  intro e
  obtain ⟨_,h,rfl⟩ := (Eventually.and hp.1 e).exists
  have ez := (hp.2 _ (show ReadsOne C (· = _) from spelling_fiber (C := C) C.kernel h)).mpr e
  exact out (ez.symm ▸ h)

theorem image_rectangle (h : ImageIndependent C E x y) (hx : x ∉ Resident C)
    (hy : y ∉ Resident E) {R : X → Y → Prop} (hr : ReadsTwo C E R)
    (yes : R x y) (s : ℕ) : RectangleOf R s := by
  obtain ⟨P,Q,hp,hq,prod⟩ := h
  exact product_rectangle id id R (image_free hp hx) (image_free hq hy) ((prod _ hr).mp yes) s

theorem image_height (low : SingletonBounds K) (mem : K W D)
    {R : X → Y → Prop} (hr : ReadsTwo C E R) : ∃ n, ¬ Ladder R n := by
  obtain ⟨n,h⟩ := real_low low mem hr
  refine ⟨n,?_⟩
  rintro ⟨a,b,e⟩
  choose u hu using fun i => C.onto (a i)
  choose v hv using fun j => E.onto (b j)
  exact h ⟨u,v,fun i j => by simpa only [hu,hv] using e i j⟩

theorem image_inner {P : Ultrafilter X} {Q : Ultrafilter Y}
    (hp : ImageTrace C x P) (hq : ImageTrace E y Q) {R : X → Y → Prop} (hr : ReadsTwo C E R) :
    Mean P (fun u => Mean Q (R u)) ↔ Mean P (fun u => R u y) := by
  apply eventually_congr
  apply Eventually.mono hp.1
  rintro _ ⟨a,ha,rfl⟩
  exact (hq.2 _ (show ReadsOne E (R (C.read a)) from over_fix hr id ha)).symm

theorem image_unique (low : SingletonBounds K) (mem : K W D)
    (ind : ImageIndependent C E x y) {P : Ultrafilter X} {Q : Ultrafilter Y}
    (hp : ImageTrace C x P) (hq : ImageTrace E y Q) :
    ImageProduct C E x y P Q := by
  obtain ⟨A,B,ha,hb,prod⟩ := ind
  intro R hr
  obtain ⟨_,no⟩ := image_height low mem hr
  have flipR : ReadsTwo E C (flip R) := binary_flip hr
  calc
    R x y ↔ Mean A (fun u => Mean B (R u)) := prod _ hr
    _ ↔ Mean A (fun u => R u y) := image_inner ha hb hr
    _ ↔ Mean A (fun u => Mean Q (R u)) := (image_inner ha hq hr).symm
    _ ↔ Mean Q (fun v => Mean A (fun u => R u v)) := limits_commute no A Q
    _ ↔ Mean Q (fun v => R x v) := image_inner hq ha flipR
    _ ↔ Mean Q (fun v => Mean P (fun u => R u v)) := (image_inner hq hp flipR).symm
    _ ↔ Mean P (fun u => Mean Q (R u)) := (limits_commute no P Q).symm

def ProjectTest (f : (I → W) → X) (g : (J → W) → Y)
    (F : (I → W) → (J → W) → Prop) (x : X) (y : Y) :=
  ∃ a b, f a = x ∧ g b = y ∧ F a b

theorem project_test [Finite I] [Finite J] (hf : Spells C f) (hg : Spells E g)
    {F : (I → W) → (J → W) → Prop} (hF : BinaryOver D M F) :
    ReadsTwo C E (ProjectTest f g F) := by
  let S := (I ⊕ J) ⊕ (C.slot ⊕ E.slot)
  let i : I → S := fun t => .inl (.inl t)
  let j : J → S := fun t => .inl (.inr t)
  let c : C.slot → S := fun t => .inr (.inl t)
  let d : E.slot → S := fun t => .inr (.inr t)
  apply over_congr (over_ex (over_and (over_slice hf i c)
    (over_and (over_slice hg j d) (over_slice hF i j))))
  intro v
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a ∘ Sum.inl,a ∘ Sum.inr,h⟩
  rintro ⟨a,b,h⟩
  exact ⟨Sum.elim a b,h⟩

def TwoMean {A B : Type} (P : Ultrafilter A) (Q : Ultrafilter B) :=
  P.bind fun x => Q.map fun y => (x,y)

theorem two_mean {A B : Type} (P : Ultrafilter A) (Q : Ultrafilter B) (R : A × B → Prop) :
    Mean (TwoMean P Q) R ↔ Mean P (fun x => Mean Q (fun y => R (x,y))) := by
  change (∀ᶠ i in Filter.bind (P : Filter A) (fun x => Filter.map (fun y => (x,y)) Q), R i) ↔ _
  simp only [eventually_bind,eventually_map,Mean]

/-- Extend a product to a filter on the prescribed fibers. Only its
restriction to definable tests is fixed by the iterated limits. -/
theorem fixed_fibers [Finite I] [Finite J] (low : SingletonBounds K) (mem : K W D)
    (el : ElementaryBase D M) (hf : Spells C f) (hg : Spells E g)
    (ind : ImageIndependent C E (f a) (g b))
    {P : Ultrafilter (I → W)} {Q : Ultrafilter (J → W)}
    (hp : Traces D M a P) (hq : Traces D M b Q) :
    ∃ U : Ultrafilter ((I → W) × (J → W)),
      Mean U (fun t => f t.1 = f a ∧ g t.2 = g b) ∧
      ∀ R, BinaryOver D M R →
        (Mean U (fun t => R t.1 t.2) ↔ Mean P (fun x => Mean Q (R x))) := by
  let A := (I → W) × (J → W)
  let fixed := fun t : A => f t.1 = f a ∧ g t.2 = g b
  let V := TwoMean P Q
  let S : Set (Set A) := {s | ∃ F, BinaryOver D M F ∧ Mean V (fun t => F t.1 t.2) ∧
    ∀ t, fixed t → F t.1 t.2 → t ∈ s}
  have meet (T : Finset (Set A)) (sub : ↑T ⊆ S) : (⋂₀ (T : Set (Set A))).Nonempty := by
    have each : ∀ i : ↥T, ∃ F, BinaryOver D M F ∧ Mean V (fun t => F t.1 t.2) ∧
        ∀ t, fixed t → F t.1 t.2 → t ∈ i.val := fun i => sub i.property
    choose F hF mF inT using each
    let H := fun x y => ∀ i, F i x y
    have hh : BinaryOver D M H := over_all hF
    have mh : Mean V (fun t => H t.1 t.2) := eventually_all.mpr mF
    have prod := image_unique low mem ind (image_trace el hf hp) (image_trace el hg hq)
    have yes : ProjectTest f g H (f a) (g b) := by
      apply (prod _ (project_test hf hg hh)).mpr
      simp only [Mean,Ultrafilter.coe_map,eventually_map]
      apply Eventually.mono ((two_mean P Q _).mp mh)
      intro u hu
      exact Eventually.mono hu fun v e => ⟨u,v,rfl,rfl,e⟩
    obtain ⟨u,v,eu,ev,h⟩ := yes
    exact ⟨(u,v),Set.mem_sInter.mpr fun s hs => inT ⟨s,hs⟩ _ ⟨eu,ev⟩ (h _)⟩
  obtain ⟨U,hU⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty S meet
  have pos (F) (hF : BinaryOver D M F) (mF : Mean V (fun t => F t.1 t.2)) :
      Mean U (fun t => F t.1 t.2) :=
    hU (show {t | F t.1 t.2} ∈ S from ⟨_,hF,mF,fun _ _ h => h⟩)
  have top : BinaryOver D M (fun _ : I → W => fun _ : J → W => True) :=
    ⟨Empty,inferInstance,.allOf (I := Empty) Empty.elim,Empty.elim,fun p => p.elim,
      fun _ => iff_of_true (fun i => i.elim) trivial⟩
  refine ⟨U,hU (show {t | fixed t} ∈ S from
    ⟨_,top,Eventually.of_forall fun _ => trivial,fun _ h _ => h⟩),fun F hF => ?_⟩
  rw [← two_mean P Q (fun t => F t.1 t.2)]
  refine ⟨fun m => ?_,pos _ hF⟩
  by_contra no
  exact (mean_neg U _).mp (pos (fun u v => ¬ F u v) (over_not hF) ((mean_neg V _).mpr no)) m

end SparseFO
