module
public import SparseFO.Images

@[expose] public section
open Filter Finset
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {W X Y I J T : Type} {D : StructureOn L W} {M : Set W}
  {K : Structures L} {C : Chart D M X} {E : Chart D M Y}
  {x : X} {y : Y} {f : (I → W) → X} {g : (J → W) → Y}
  {a : I → W} {b : J → W}

abbrev Outside (M : Set W) := {x // x ∉ M}

def Concentrated (D : StructureOn L W) (M : Set W) (a : I → W) (u : Outside M) :=
  ∀ i, ∀ h : a i ∉ M, Depends D M u ⟨_,h⟩

structure Naming (C : Chart D M X) (x : X) where
  slot : Type
  [small : Finite slot]
  args : slot → W
  value : (slot → W) → X
  spells : Spells C value
  gives : value args = x

attribute [instance] Naming.small

def Supports (C : Chart D M X) (x : X) (u : Outside M) :=
  ∃ d : Naming C x, Concentrated D M d.args u

theorem supports_formula (el : ElementaryBase D M)
    {u : Outside M} (c : Concentrated D M a u) [Finite I]
    {R : (I → W) → X → Prop} (h : BinaryOver D M fun v z => R v (C.read z))
    (single : ∀ y, R a y ↔ x = y) : Supports C x u := by
  obtain ⟨f,hf,e⟩ := isolate_name el h single
  exact ⟨⟨I,a,f,hf,e⟩,c⟩

theorem supports_congr (low : SingletonBounds K) (mem : K W D) (el : ElementaryBase D M)
    {u v : Outside M} (s : Supports C x u) (d : Depends D M u v) : Supports C x v := by
  obtain ⟨p,c⟩ := s
  have eq := dependence_equivalence low mem el
  exact ⟨p,fun i h => eq.trans (eq.symm d) (c i h)⟩

theorem different_independent (low : SingletonBounds K) (mem : K W D) (el : ElementaryBase D M)
    {u v : Outside M} (s : Supports C x u) (t : Supports E y v)
    (diff : ¬ Depends D M u v) : ImageIndependent C E x y := by
  obtain ⟨p,c⟩ := s
  obtain ⟨q,d⟩ := t
  have h : IndependentOver D M p.args q.args := by
    apply cross_independence low mem el
    intro i j hi hj dep
    have eq := dependence_equivalence low mem el
    exact diff (eq.trans (c i hi) (eq.trans dep (eq.symm (d j hj))))
  simpa only [p.gives,q.gives] using image_independent el p.spells q.spells h

theorem support_unique (low : SingletonBounds K) (mem : K W D) (el : ElementaryBase D M)
    {u v : Outside M} (s : Supports C x u) (t : Supports C x v) (hx : x ∉ Resident C) :
    Depends D M u v := by
  by_contra bad
  obtain ⟨l,r,li,_,yes⟩ := image_rectangle (different_independent low mem el s t bad)
    hx hx (R := Eq) C.kernel rfl 2
  exact (show (0 : Fin 2) ≠ 1 by decide) (li ((yes 0 0).trans (yes 1 0).symm))

theorem diag_out (U : Ultrafilter T) {z : W} (hz : z ∉ M) :
    DiagonalAt U z ∉ DiagonalAt U '' M := by
  rintro ⟨v,hv,e⟩
  exact hz ((diag_inj U e) ▸ hv)

theorem diag_dep [Nonempty W] (low : SingletonBounds K) (mem : K W D)
    (el : ElementaryBase D M) (U : Ultrafilter T) {u v : Outside M} (h : Depends D M u v) :
    Depends (PowerModel D U) (DiagonalAt U '' M)
      ⟨_,diag_out U u.property⟩ ⟨_,diag_out U v.property⟩ :=
  fun ind => h (power_reflect low mem el U ind)

/-- Any tuple defining the same outside point in the power must meet
the component of the original defining block. -/
theorem power_touch [Finite I] [Nonempty W] (low : SingletonBounds K) (mem : K W D)
    (el : ElementaryBase D M) (U : Ultrafilter T) (hf : Spells C f) (out : f a ∉ Resident C)
    {u : Outside M} (c : Concentrated D M a u) (r : T → I → W)
    (same : Mean U (fun t => f (r t) = f a)) :
    ∃ j, ∃ h : LiftBlock U r j ∉ DiagonalAt U '' M,
      Depends (PowerModel D U) (DiagonalAt U '' M) ⟨_,diag_out U u.property⟩ ⟨_,h⟩ := by
  have pm : Powers K _ (PowerModel D U) := ⟨W,T,inferInstance,D,U,mem,HEq.rfl,rfl⟩
  have law := power_bounds low
  have base := power_base U el
  by_contra! no
  have ind : IndependentOver (PowerModel D U) (DiagonalAt U '' M) (DiagonalAt U ∘ a) (LiftBlock U r) := by
    apply cross_independence law pm base
    intro i j hi hj dep
    have outside : a i ∉ M := fun h => hi ⟨_,h,rfl⟩
    exact no j hj ((dependence_equivalence law pm base).trans (diag_dep low mem el U (c i outside)) dep)
  obtain ⟨P,hp⟩ := traces_exist el a
  obtain ⟨S,hs,e⟩ := power_compare U (spelling_eq hf hf)
  have yes : S (DiagonalAt U ∘ a) (LiftBlock U r) :=
    (e (fun _ => a) r).mpr (Eventually.mono same fun _ eq => eq.symm)
  have use := (substitute_left law pm ind (power_trace U hp) hs).mp yes
  simp only [Mean,Ultrafilter.coe_map,eventually_map] at use
  obtain ⟨v,hv,hit⟩ := (hp.1.and use).exists
  obtain ⟨t,et,ht⟩ := (Eventually.and ((e (fun _ => v) r).mp hit) same).exists
  have eq : f v = f a := et.trans ht
  exact out (eq ▸ spelling_base el hf hv)

theorem independent_different [Nonempty W] (low : SingletonBounds K) (mem : K W D)
    (el : ElementaryBase D M) {u v : Outside M} (s : Supports C x u) (t : Supports E y v)
    (hx : x ∉ Resident C) (hy : y ∉ Resident E) (ind : ImageIndependent C E x y) :
    ¬ Depends D M u v := by
  intro same
  obtain ⟨p,c⟩ := s
  obtain ⟨q,d⟩ := t
  obtain ⟨P,hp⟩ := traces_exist el p.args
  obtain ⟨Q,hq⟩ := traces_exist el q.args
  rw [← p.gives,← q.gives] at ind
  obtain ⟨U,fix,prod⟩ := fixed_fibers low mem el p.spells q.spells ind hp hq
  have real := power_joint U Prod.fst Prod.snd hp.1 hq.1 prod
  obtain ⟨i,_,di⟩ := power_touch low mem el U p.spells (by rwa [p.gives]) c Prod.fst
    (Eventually.mono fix fun _ e => e.1)
  obtain ⟨j,_,dj⟩ := power_touch low mem el U q.spells (by rwa [q.gives]) d Prod.snd
    (Eventually.mono fix fun _ e => e.2)
  have pm : Powers K _ (PowerModel D U) := ⟨W,_,inferInstance,D,U,mem,HEq.rfl,rfl⟩
  have eq := dependence_equivalence (power_bounds low) pm (power_base U el)
  have dep := eq.trans (eq.symm di) (eq.trans (diag_dep low mem el U same) dj)
  exact dep (independent_pre real (fun _ => i) (fun _ => j))

theorem support_iff [Nonempty W] (low : SingletonBounds K) (mem : K W D)
    (el : ElementaryBase D M) {u v : Outside M} (s : Supports C x u) (t : Supports E y v)
    (hx : x ∉ Resident C) (hy : y ∉ Resident E) :
    ImageIndependent C E x y ↔ ¬ Depends D M u v :=
  ⟨independent_different low mem el s t hx hy,different_independent low mem el s t⟩

end SparseFO
