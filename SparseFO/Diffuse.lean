module
public import SparseFO.Interalgebraicity

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {X Y I J : Type} {D : StructureOn L X} {M : Set X}
  {E : StructureOn L Y} {x : I → X} {i : I} {P : Ultrafilter (I → X)}

def RealizesType (D : StructureOn L X) (M : Set X) (x : I → X) (P : Ultrafilter (I → X)) :=
  ∀ R, Over D M R → (R x ↔ Mean P R)

theorem diffuse_witness [Finite I] (out : ¬ Algebraic D M (x i)) {R : (I → X) → Prop}
    (hr : Over D M R) (hit : R x) (s : Finset X) : ∃ a, R a ∧ a i ∉ s := by
  by_contra! bad
  have eq : Over D M (fun w : I ⊕ Unit → X => w (.inl i) = w (.inr ())) :=
    larger_base (plain_eq D _ _) (Set.empty_subset _)
  exact out ⟨_,over_ex (over_and (over_pre hr Sum.inl) eq),⟨x,hit,rfl⟩,
    s,fun y ⟨a,h,t⟩ => (show a i = y from t) ▸ bad a h⟩

theorem diffuse_type [Finite I] (out : ¬ Algebraic D M (x i)) :
    ∃ P, RealizesType D M x P ∧ ∀ z, ¬ Mean P (fun a => a i = z) := by
  let A : Set (Set (I → X)) := {s | ∃ R, Over D M R ∧ R x ∧
    ∃ t : Finset X, ∀ a, R a → a i ∉ t → a ∈ s}
  have finite (S : Finset (Set (I → X))) (h : ↑S ⊆ A) :
      (⋂₀ (S : Set (Set (I → X)))).Nonempty := by
    have each (j : ↥S) : ∃ R, Over D M R ∧ R x ∧
        ∃ t : Finset X, ∀ a, R a → a i ∉ t → a ∈ j.val := h j.property
    choose R hr hit t ok using each
    obtain ⟨a,yes,no⟩ := diffuse_witness out (over_all hr) hit (univ.biUnion t)
    exact ⟨a,Set.mem_sInter.mpr (fun s hs => ok ⟨s,hs⟩ a (yes _)
      (fun g => no (mem_biUnion.mpr ⟨⟨s,hs⟩,mem_univ _,g⟩)))⟩
  obtain ⟨U,hU⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty A finite
  have pos (R) (h : Over D M R) (yes : R x) : Mean U R :=
    hU (show {a | R a} ∈ A from ⟨R,h,yes,∅,fun _ a _ => a⟩)
  refine ⟨U,fun R h => ⟨pos R h,fun g => ?_⟩,fun z => ?_⟩
  · exact Classical.byContradiction (fun no => (mean_neg _ _).mp (pos _ (over_not h) no) g)
  apply (mean_neg _ _).mp
  exact hU (show {a | a i ≠ z} ∈ A from ⟨_,larger_base (plain_eq D i i) (Set.empty_subset _),
    rfl,{z},fun _ _ g => fun e => g (mem_singleton.mpr e)⟩)

theorem type_fixes (h : RealizesType D M x P) (hx : x i ∈ M) :
    Mean P (fun a => a i = x i) :=
  (h _ ⟨Unit,inferInstance,.mark () i,fun _ => {x i},fun _ => by simpa,
    fun _ => mem_singleton⟩).mp rfl

theorem realigned [Finite I] {a : I → X} {b : J → X}
    {p : Ultrafilter (I → X)} {q t : Ultrafilter (J → X)}
    (hp : Traces D M a p) (hq : Traces D M b q)
    (prod : ProductType D M a b p q) (ht : RealizesType D M b t)
    {R : (I → X) → (J → X) → Prop} (hr : BinaryOver D M R) :
    R a b ↔ Mean (TwoMean p t) (fun u => R u.1 u.2) := by
  rw [two_mean]
  exact (prod _ hr).trans ((product_inner hp hq hr).trans
    (eventually_congr (hp.1.mono fun _ h => ht _ (over_fix hr id h))))

theorem trace_diffuse (h : Traces D M x P) (out : x i ∉ M) (z : X) :
    ¬ Mean P (fun a => a i = z) :=
  point_diffuse out (marginal h (fun _ => i)) z

def SameTuple (D : StructureOn L X) (x : I → X) (E : StructureOn L Y) (y : I → Y) :=
  ∀ (P : Type) [Finite P] (p : RealFO L P I),
    RealSat D p (fun _ => ∅) x ↔ RealSat E p (fun _ => ∅) y

def AllFree (K : Structures L) (D : StructureOn L X) (x : I → X) :=
  ∀ i j, i ≠ j → FreeIn K D (x i) (x j)

theorem tuple_trans {W : Type} {G : StructureOn L W} {y : I → Y} {z : I → W}
    (a : SameTuple D x E y) (b : SameTuple E y G z) :
    SameTuple D x G z := fun P _ p => (a P p).trans (b P p)

theorem free_transport {K : Structures L} {y : I → Y}
    (h : SameTuple D x E y) (fr : AllFree K D x) : AllFree K E y := by
  intro i j ne P _ p hit
  apply fr i j ne P p
  have e {T : Type} (u : I → T) : u ∘ AtTwo i j = AtTwo (u i) (u j) :=
    by funext z; cases z <;> rfl
  have t := h P (.subst id (AtTwo i j) p)
  simp only [RealSat,comp_id,e] at t
  exact t.mpr hit

theorem enlarge_law (law : ComponentTheory D) (h : Enlargement D E) : ComponentTheory E :=
  fun g => law (enlarge_trans h g)

theorem outside_draw {T : Type} (U : Ultrafilter T) (f : T → X)
    (diff : ∀ z, ¬ Mean U (fun i => f i = z)) :
    LiftPoint U f ∉ DiagonalAt U '' Set.univ := by
  rintro ⟨z,_,h⟩
  exact diff z ((lift_equal _ _ _).mp h.symm)

theorem universal_base (D : StructureOn L X) : ElementaryBase D Set.univ := by
  rintro _ _ _ _ ⟨v,t⟩
  exact ⟨v,fun _ => trivial,t⟩

end SparseFO
