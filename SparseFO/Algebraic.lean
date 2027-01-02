module
public import SparseFO.Parameters

@[expose] public section
open Filter Function Finset
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {X Y I J : Type} {D : StructureOn L X} {M A : Set X}
  {v : Bool → X} {c : Bool} {d : ℕ} {R : (Bool → X) → (J → X) → Prop}

/-- A finite definable set containing x, using parameters from M. -/
def Algebraic (D : StructureOn L X) (M : Set X) (x : X) :=
  ∃ (T : (Unit → X) → Prop), Over D M T ∧ T (Point x) ∧
    ∃ S : Finset X, ∀ y, T (Point y) → y ∈ S

def GuardFiber (R : (Bool → X) → (J → X) → Prop) (c : Bool) (d : ℕ)
    (v : Bool → X) (z : J → X) :=
  R v z ∧ ∃ a : Fin d → X, ∀ w, w (!c) = v (!c) → R w z → w c ∈ Set.range a

theorem guard_definable (hr : BinaryOver D ∅ R) (c : Bool) (d : ℕ) :
    BinaryOver D ∅ (GuardFiber R c d) := by
  let B := Bool ⊕ (Fin d ⊕ (Bool ⊕ J))
  let p : Bool → B := Sum.inl
  let t : Bool → B := fun i => .inr (.inr (.inl i))
  let z : J → B := fun i => .inr (.inr (.inr i))
  let u : Fin d → B := fun i => .inr (.inl i)
  have h := over_not (over_and (plain_eq D (p (!c)) (t (!c)))
    (over_and (over_slice hr p z) (over_all fun i => over_not (plain_eq D (u i) (p c)))))
  apply over_congr (over_and hr (over_ex (over_forall h)))
  intro a
  apply and_congr_right
  intro _
  apply exists_congr
  intro s
  apply forall_congr'
  intro w
  change (¬ (w (!c) = a (.inl (!c)) ∧ R w (a ∘ Sum.inr) ∧ ∀ i, s i ≠ w c)) ↔ _
  simp [Set.mem_range]

theorem guard_limited (R : (Bool → X) → (J → X) → Prop) (c : Bool) (d : ℕ) [Nonempty X] :
    Limited (GuardFiber R c d) c d := by
  intro y z
  by_cases ex : ∃ u, u (!c) = y ∧ GuardFiber R c d u z
  · obtain ⟨u,eq,_,a,h⟩ := ex
    exact ⟨a,fun w hw g => h _ (hw.trans eq.symm) g.1⟩
  exact ⟨fun _ => Classical.ofNonempty,fun w t r => (ex ⟨w,t,r⟩).elim⟩

theorem algebraic_guard (h : Algebraic D (insert (v (!c)) M) (v c)) :
    ∃ (J : Type) (_ : Finite J) (z : J → X) (R : (Bool → X) → (J → X) → Prop) (d : ℕ),
      InBase M z ∧ BinaryOver D ∅ R ∧ R v z ∧ Limited R c d := by
  let _ : Nonempty X := ⟨v c⟩
  obtain ⟨T,ht,hit,s,bound⟩ := h
  obtain ⟨I,_,a,F,ha,hf,e⟩ := parameters ht
  let J := {i // a i ∈ M}
  let z := fun i : J => a i.val
  let f : I → Bool ⊕ J := fun i =>
    if g : a i ∈ M then .inr ⟨i,g⟩ else .inl (!c)
  let G := fun (w : Bool → X) (b : J → X) => F (Sum.elim w b ∘ f) (Point (w c))
  have hg : BinaryOver D ∅ G := by
    have eta (u : Bool ⊕ J → X) : Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) = u :=
      by funext i; cases i <;> rfl
    simp only [BinaryOver,G,eta]
    exact over_slice hf f (fun _ => Sum.inl c)
  have same (w : Bool → X) (g : w (!c) = v (!c)) : G w z ↔ T (Point (w c)) := by
    have eq : Sum.elim w z ∘ f = a := by
      funext i
      simp only [comp_apply,f]
      split
      · rfl
      next out => exact g.trans (((ha i : a i = v (!c) ∨ a i ∈ M).resolve_right out).symm)
    unfold G
    rw [eq]
    exact (e _).symm
  let k := Fintype.card ↥s
  let p : ↥s ≃ Fin k := Fintype.equivFin _
  refine ⟨J,inferInstance,z,_,k,fun i => i.property,guard_definable hg c k,
    ⟨(same v rfl).mpr hit,fun i => (p.symm i).val,?_⟩,guard_limited _ _ _⟩
  intro w g q
  let i : ↥s := ⟨w c,bound _ ((same w g).mp q)⟩
  exact ⟨p i,by simp [i]⟩

variable [Nonempty X] {T : Type} {U : Ultrafilter T}

omit [Nonempty X] in
theorem lift_limited {S : (Bool → PowerSpace U X) → (J → PowerSpace U X) → Prop}
    (e : ∀ a b, S (LiftBlock U a) (LiftBlock U b) ↔ Mean U (fun t => R (a t) (b t)))
    (fin : Limited R c d) : Limited S c d := by
  intro y z
  choose a ha using fun t => fin (y.out t) (ReadBlock z t)
  refine ⟨LiftBlock U a,fun w wy hit => ?_⟩
  rw [← block_read U w,← block_read U z,e] at hit
  have same : Mean U (fun t => ReadBlock w t (!c) = y.out t) :=
    (lift_equal U _ _).mp ((congrFun (block_read U w) _).trans (wy.trans (Quotient.out_eq y).symm))
  have ev : Mean U (fun t => ∃ i, a t i = ReadBlock w t c) :=
    Eventually.mono (Eventually.and same hit) fun t h => ha t _ h.1 h.2
  obtain ⟨i,g⟩ := (finite_mean_exists U (fun i t => a t i = ReadBlock w t c)).mpr ev
  exact ⟨i,((lift_equal U _ _).mpr g).trans (congrFun (block_read U w) c)⟩

theorem diagram_lift [Finite I] {f : X → PowerSpace U X}
    (h : KeepsDiagram D (PowerModel D U) A f) {R : (I → X) → Prop}
    {S : (I → PowerSpace U X) → Prop} (hs : Over (PowerModel D U) ∅ S)
    (e : ∀ a, S (DiagonalAt U ∘ a) ↔ R a) (v : I → X) (hv : InBase A v) :
    S (f ∘ v) ↔ R v := by
  obtain ⟨P,_,p,t⟩ := unmarked_test hs
  refine (t _).symm.trans ((h I P p v hv).symm.trans ?_)
  have eq := power_truth (D := D) U p (fun _ => ∅) (fun _ _ => ∅)
    (fun _ _ => by simp [mean_const]) (fun _ => v)
  exact ((eq.trans (mean_const _ _)).symm.trans (t _)).trans (e v)

omit [Nonempty X] in
theorem pull_ladder
    {R : (I → X) → (J → X) → Prop}
    {S : (I → PowerSpace U X) → (J → PowerSpace U X) → Prop}
    (e : ∀ a b, S (LiftBlock U a) (LiftBlock U b) ↔ Mean U (fun t => R (a t) (b t)))
    (h : Ladder S d) : Ladder R d := by
  obtain ⟨a,b,h⟩ := h
  have ev (i j) : Mean U (fun t => R (ReadBlock (a i) t) (ReadBlock (b j) t) ↔ i ≤ j) := by
    have g := e (ReadBlock (a i)) (ReadBlock (b j))
    rw [block_read,block_read,h] at g
    by_cases t : i ≤ j
    · simpa only [t,iff_true] using g.mp t
    simpa only [t,iff_false,mean_neg] using mt g.mpr t
  obtain ⟨t,ht⟩ := (eventually_all.mpr fun i => eventually_all.mpr (ev i)).exists
  exact ⟨_,_,ht⟩

end SparseFO
