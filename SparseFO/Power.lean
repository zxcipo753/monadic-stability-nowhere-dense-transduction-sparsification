module
public import SparseFO.Ultra
public import SparseFO.Essential

@[expose] public section
open Filter Finset
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {W T I J P : Type} {D : StructureOn L W} {M : Set W}

abbrev PowerSpace (U : Ultrafilter T) (W : Type) := Ultra U (fun _ => W)

def LiftBlock (U : Ultrafilter T) (a : T → I → W) : I → PowerSpace U W :=
  fun i => LiftPoint U fun t => a t i

def DiagonalAt (U : Ultrafilter T) (x : W) : PowerSpace U W := LiftPoint U fun _ => x

noncomputable def ReadBlock {U : Ultrafilter T} (a : I → PowerSpace U W) (t : T) (i : I) :=
  (a i).out t

theorem block_read (U : Ultrafilter T) (a : I → PowerSpace U W) :
    LiftBlock U (ReadBlock a) = a := funext fun i => Quotient.out_eq (a i)

theorem diag_inj (U : Ultrafilter T) : Function.Injective (DiagonalAt (W := W) U) :=
  fun x y e => (mean_const U (x = y)).mp ((lift_equal U _ _).mp e)

theorem read_lift [Finite I] (U : Ultrafilter T) (a : T → I → W) :
    Mean U fun t => ReadBlock (LiftBlock U a) t = a t := by
  have e : ∀ᶠ t in (U : Filter T), ∀ i, ReadBlock (LiftBlock U a) t i = a t i :=
    eventually_all.mpr fun i => (lift_equal U _ _).mp (Quotient.out_eq (LiftBlock U a i))
  exact e.mono fun _ => funext

noncomputable def PowerModel (D : StructureOn L W) (U : Ultrafilter T) :
    StructureOn L (PowerSpace U W) :=
  fun k r a => Mean U fun t => D k r (ReadBlock a t)

theorem finite_mean_exists [Finite I] (U : Ultrafilter T) (p : I → T → Prop) :
    (∃ i, Mean U (p i)) ↔ Mean U (fun t => ∃ i, p i t) := by
  constructor
  · rintro ⟨i,h⟩
    exact Eventually.mono h fun _ a => ⟨i,a⟩
  intro h
  by_contra! bad
  have all : ∀ᶠ t in (U : Filter T), ∀ i, ¬ p i t :=
    eventually_all.mpr fun i => (mean_neg U _).mpr (bad i)
  obtain ⟨_,a,⟨i,b⟩⟩ := (all.and h).exists
  exact a i b

/-- Transfer with arbitrary internal interpretations of all marks.
The application to finite marks uses a fixed finite index set for each mark. -/
theorem power_truth [Nonempty W] (U : Ultrafilter T) (f : RealFO L P I)
    (m : P → Finset (PowerSpace U W)) (n : T → P → Finset W)
    (marks : ∀ p x, LiftPoint U x ∈ m p ↔ Mean U (fun t => x t ∈ n t p))
    (a : T → I → W) :
    RealSat (PowerModel D U) f m (LiftBlock U a) ↔ Mean U (fun t => RealSat D f (n t) (a t)) := by
  induction f with
  | eq i j => exact lift_equal U _ _
  | atom r v =>
    simp only [RealSat,PowerModel]
    exact eventually_congr (Eventually.mono (read_lift U (fun t => a t ∘ v))
      fun _ e => iff_of_eq (congrArg (D _ r) e))
  | mark p v => exact marks _ _
  | neg f ih => simp only [RealSat,ih m n marks,mean_neg]
  | conj f g ih jh =>
    simp only [RealSat,ih m n marks,jh m n marks,Mean,eventually_and]
  | allOf f ih =>
    simp only [RealSat,fun i => ih i m n marks,Mean,eventually_all]
  | @ex P I J _ f ih =>
    have aux (b : T → J → W) :
        Sum.elim (LiftBlock U b) (LiftBlock U a) = LiftBlock U (fun t => Sum.elim (b t) (a t)) :=
      by funext i; cases i <;> rfl
    simp only [RealSat]
    constructor
    · rintro ⟨b,h⟩
      rw [← block_read U b,aux] at h
      exact Eventually.mono ((ih m n marks _).mp h) fun _ e => ⟨_,e⟩
    intro h
    have ex (t : T) : ∃ b, (∃ y, RealSat D f (n t) (Sum.elim y (a t))) →
        RealSat D f (n t) (Sum.elim b (a t)) := by
      by_cases g : ∃ y, RealSat D f (n t) (Sum.elim y (a t))
      · exact ⟨g.choose,fun _ => g.choose_spec⟩
      exact ⟨fun _ => Classical.ofNonempty,fun e => (g e).elim⟩
    choose b hb using ex
    refine ⟨LiftBlock U b,?_⟩
    rw [aux,ih m n marks]
    exact Eventually.mono h hb
  | subst g h f ih => exact ih (m ∘ g) (fun t => n t ∘ g) (fun p => marks (g p)) _

theorem power_marks (U : Ultrafilter T) (m : P → Finset (PowerSpace U W)) :
    ∃ n : T → P → Finset W, ∀ p x, LiftPoint U x ∈ m p ↔ Mean U (fun t => x t ∈ n t p) := by
  refine ⟨fun t p => (m p).image (fun z => z.out t),fun p x => ?_⟩
  rw [← show Mean U (fun t => ∃ i : ↥(m p), i.val.out t = x t) ↔
      Mean U (fun t => x t ∈ (m p).image (fun z => z.out t)) from
    mean_congr U (fun t => by simp)]
  rw [← finite_mean_exists U (fun i : ↥(m p) => fun t => i.val.out t = x t)]
  simp only [← lift_equal,show ∀ z : PowerSpace U W, LiftPoint U z.out = z from Quotient.out_eq]
  simp

theorem constant_marks (U : Ultrafilter T) (m : P → Finset W) (p : P) (x : T → W) :
    LiftPoint U x ∈ (m p).image (DiagonalAt U) ↔ Mean U (fun t => x t ∈ m p) := by
  have eq (t) : x t ∈ m p ↔ ∃ i : ↥(m p), i.val = x t := by simp
  rw [mean_congr U eq,← finite_mean_exists U (fun i : ↥(m p) => fun t => i.val = x t)]
  simp only [← lift_equal,mem_image,DiagonalAt]
  simp

variable [Nonempty W]

theorem power_up (U : Ultrafilter T) {R : (I → W) → Prop} (h : Over D M R) :
    ∃ S, Over (PowerModel D U) (DiagonalAt U '' M) S ∧
      ∀ a, S (LiftBlock U a) ↔ Mean U (fun t => R (a t)) := by
  obtain ⟨P,_,f,m,hm,e⟩ := h
  let n := fun p => (m p).image (DiagonalAt U)
  refine ⟨RealSat (PowerModel D U) f n,⟨P,inferInstance,f,n,?_,fun _ => Iff.rfl⟩,fun a =>
    (power_truth U f n (fun _ => m) (constant_marks U m) a).trans (mean_congr U fun _ => e _)⟩
  intro p y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact ⟨_,hm p hx,rfl⟩

theorem power_down (U : Ultrafilter T) {S : (I → PowerSpace U W) → Prop}
    (h : Over (PowerModel D U) (DiagonalAt U '' M) S) :
    ∃ R, Over D M R ∧ ∀ a, S (LiftBlock U a) ↔ Mean U (fun t => R (a t)) := by
  obtain ⟨P,_,f,n,hn,e⟩ := h
  have pull (p : P) : ∃ m : Finset W, ↑m ⊆ M ∧ m.image (DiagonalAt U) = n p := by
    have ex (z : ↥(n p)) : ∃ x ∈ M, DiagonalAt U x = z.val := hn p z.property
    choose x hx he using ex
    refine ⟨univ.image x,?_,?_⟩
    · intro y hy
      obtain ⟨z,_,rfl⟩ := mem_image.mp hy
      exact hx z
    ext y
    simp [image_image,Function.comp_def,he]
  choose m hm eq using pull
  have same : n = fun p => (m p).image (DiagonalAt U) := funext fun p => (eq p).symm
  refine ⟨RealSat D f m,⟨P,inferInstance,f,m,hm,fun _ => Iff.rfl⟩,fun a => ?_⟩
  rw [← e,same]
  exact power_truth U f _ (fun _ => m) (constant_marks U m) a

theorem power_base (U : Ultrafilter T) (el : ElementaryBase D M) :
    ElementaryBase (PowerModel D U) (DiagonalAt U '' M) := by
  rintro I _ S h ⟨a,ha⟩
  obtain ⟨R,hr,e⟩ := power_down U h
  rw [← block_read U a,e] at ha
  obtain ⟨t,ht⟩ := Eventually.exists ha
  obtain ⟨b,hb,g⟩ := el I R hr ⟨_,ht⟩
  exact ⟨LiftBlock U fun _ => b,fun i => ⟨_,hb i,rfl⟩,
    (e _).mpr ((mean_const U _).mpr g)⟩

def Powers (K : Structures L) : Structures L := fun X E =>
  ∃ (W T : Type) (_ : Nonempty W) (D : StructureOn L W) (U : Ultrafilter T),
    K W D ∧ HEq E (PowerModel D U) ∧ X = PowerSpace U W

theorem power_bounds {K : Structures L} (low : SingletonBounds K) :
    SingletonBounds (Powers K) := by
  intro P _ f
  obtain ⟨n,ban⟩ := low P f
  refine ⟨n,?_⟩
  rintro X E ⟨A,B,_,F,U,hF,eq,rfl⟩ m ⟨a,b,lad⟩
  cases eq
  obtain ⟨r,hr⟩ := power_marks U m
  have hit (i j) : ∀ᶠ t in (U : Filter B),
      Evaluate F f (r t) (ReadBlock (a i) t) (ReadBlock (b j) t) ↔ i ≤ j := by
    let v := fun t => Sum.elim (ReadBlock (a i) t) (ReadBlock (b j) t)
    have ev := power_truth (D := F) U f m r hr v
    have same : LiftBlock U v = Sum.elim (a i) (b j) := by
      funext x
      cases x with
      | inl k => exact congrFun (block_read U (a i)) k
      | inr k => exact congrFun (block_read U (b j)) k
    rw [same] at ev
    by_cases g : i ≤ j
    · exact Eventually.mono (ev.mp ((lad i j).mpr g)) fun _ e => iff_of_true e g
    exact Eventually.mono ((mean_neg U _).mpr (fun h => g ((lad i j).mp (ev.mpr h))))
      fun _ e => iff_of_false e g
  obtain ⟨t,h⟩ := (eventually_all.mpr fun i => eventually_all.mpr (hit i)).exists
  exact ban A F hF (r t) ⟨_,_,h⟩


theorem power_compare (U : Ultrafilter T) {R : (I → W) → (J → W) → Prop}
    (h : BinaryOver D M R) :
    ∃ S, BinaryOver (PowerModel D U) (DiagonalAt U '' M) S ∧
      ∀ a b, S (LiftBlock U a) (LiftBlock U b) ↔ Mean U (fun t => R (a t) (b t)) := by
  obtain ⟨F,hF,e⟩ := power_up U h
  refine ⟨fun a b => F (Sum.elim a b),?_,?_⟩
  · have eta (a : I ⊕ J → PowerSpace U W) : Sum.elim (a ∘ Sum.inl) (a ∘ Sum.inr) = a :=
      by funext i; cases i <;> rfl
    simpa only [BinaryOver,eta] using hF
  intro a b
  have same : Sum.elim (LiftBlock U a) (LiftBlock U b) =
      LiftBlock U (fun t => Sum.elim (a t) (b t)) := by funext i; cases i <;> rfl
  simp only [same]
  exact e (fun t => Sum.elim (a t) (b t))

theorem power_trace (U : Ultrafilter T) {a : I → W} {P : Ultrafilter (I → W)}
    (h : Traces D M a P) :
    Traces (PowerModel D U) (DiagonalAt U '' M) (DiagonalAt U ∘ a) (P.map (fun z => DiagonalAt U ∘ z)) := by
  constructor
  · rw [Ultrafilter.coe_map,eventually_map]
    exact h.1.mono fun _ g i => ⟨_,g i,rfl⟩
  intro S hs
  obtain ⟨R,hr,e⟩ := power_down U hs
  have eq (x : I → W) : S (DiagonalAt U ∘ x) ↔ R x := (e (fun _ => x)).trans (mean_const U _)
  simp only [Ultrafilter.coe_map,eventually_map,eq]
  exact h.2 _ hr

theorem power_reflect [Finite I] [Finite J] {K : Structures L}
    (low : SingletonBounds K) (mem : K W D) (el : ElementaryBase D M)
    (U : Ultrafilter T) {a : I → W} {b : J → W}
    (ind : IndependentOver (PowerModel D U) (DiagonalAt U '' M) (DiagonalAt U ∘ a) (DiagonalAt U ∘ b)) :
    IndependentOver D M a b := by
  obtain ⟨P,hp⟩ := traces_exist el a
  obtain ⟨Q,hq⟩ := traces_exist el b
  have pm : Powers K _ (PowerModel D U) := ⟨W,T,inferInstance,D,U,mem,HEq.rfl,rfl⟩
  have prod := product_unique (power_bounds low) pm ind (power_trace U hp) (power_trace U hq)
  refine ⟨P,Q,hp,hq,fun R hr => ?_⟩
  obtain ⟨S,hs,e⟩ := power_compare U hr
  have eq (x : I → W) (y : J → W) : S (DiagonalAt U ∘ x) (DiagonalAt U ∘ y) ↔ R x y :=
    (e (fun _ => x) (fun _ => y)).trans (mean_const U _)
  simpa only [Ultrafilter.coe_map,eventually_map,eq] using prod S hs

theorem power_joint (U : Ultrafilter T) (a : T → I → W) (b : T → J → W)
    {P : Ultrafilter (I → W)} {Q : Ultrafilter (J → W)}
    (hp : Mean P (InBase M)) (hq : Mean Q (InBase M))
    (prod : ∀ R, BinaryOver D M R →
      (Mean U (fun t => R (a t) (b t)) ↔ Mean P (fun x => Mean Q (R x)))) :
    IndependentOver (PowerModel D U) (DiagonalAt U '' M) (LiftBlock U a) (LiftBlock U b) := by
  let p := P.map (fun x => DiagonalAt U ∘ x)
  let q := Q.map (fun y => DiagonalAt U ∘ y)
  have joint : ProductType (PowerModel D U) (DiagonalAt U '' M) (LiftBlock U a) (LiftBlock U b) p q := by
    intro S hs
    obtain ⟨R,hr,e⟩ := power_down U hs
    let F := fun x y => R (Sum.elim x y)
    have hf : BinaryOver D M F := by
      have eta (v : I ⊕ J → W) : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v :=
        by funext i; cases i <;> rfl
      simpa only [BinaryOver,F,eta] using hr
    have eq (x : T → I → W) (y : T → J → W) :
        S (LiftBlock U x) (LiftBlock U y) ↔ Mean U (fun t => F (x t) (y t)) :=
      e (fun t => Sum.elim (x t) (y t))
    have diag (x : I → W) (y : J → W) : S (DiagonalAt U ∘ x) (DiagonalAt U ∘ y) ↔ F x y :=
      (eq (fun _ => x) (fun _ => y)).trans (mean_const U _)
    simp only [p,q,Ultrafilter.coe_map,eventually_map,diag,eq]
    exact prod _ hf
  refine ⟨p,q,⟨?_,?_⟩,⟨?_,?_⟩,joint⟩
  · unfold p
    rw [Ultrafilter.coe_map,eventually_map]
    exact Eventually.mono hp fun _ g i => ⟨_,g i,rfl⟩
  · intro R hr
    simpa only [eventually_const] using joint (fun x _ => R x) (over_pre hr Sum.inl)
  · unfold q
    rw [Ultrafilter.coe_map,eventually_map]
    exact Eventually.mono hq fun _ g i => ⟨_,g i,rfl⟩
  intro R hr
  simpa only [eventually_const] using joint (fun _ y => R y) (over_pre hr Sum.inr)

end SparseFO
