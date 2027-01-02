module
public import SparseFO.Components
public import SparseFO.Swaps

@[expose] public section
open Filter Finset
open scoped Classical
namespace SparseFO

variable {W X Y I J U B N : Type} {H : Facts U B N X}
  {Lang : ℕ → Type} {K : Structures Lang} {D : StructureOn Lang W} {M : Set W}

def RectangleOf (R : X → Y → Prop) (s : ℕ) :=
  ∃ a : Fin s → X, ∃ b : Fin s → Y, Function.Injective a ∧ Function.Injective b ∧
    ∀ i j, R (a i) (b j)

theorem large_distinct {P : Ultrafilter W} (f : W → X)
    (free : ∀ x, ¬ Mean P (fun a => f a = x)) {T : W → Prop} (h : Mean P T)
    (s : ℕ) : ∃ a : Fin s → W, Function.Injective (f ∘ a) ∧ ∀ i, T (a i) := by
  induction s with
  | zero => exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ s ih =>
    obtain ⟨a,inj,t⟩ := ih
    have avoid : ∀ᶠ x in (P : Filter W), ∀ i, f x ≠ f (a i) :=
      eventually_all.mpr fun i => (mean_neg P _).mpr (free _)
    obtain ⟨x,hx,out⟩ := (avoid.and h).exists
    refine ⟨Fin.cons x a,?_,Fin.cases out t⟩
    intro i j e
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · exact (hx _ e).elim
    · exact (hx _ e.symm).elim
    exact congrArg Fin.succ (inj e)

theorem product_rectangle {P : Ultrafilter I} {Q : Ultrafilter J}
    (f : I → X) (g : J → Y) (R : X → Y → Prop)
    (left : ∀ x, ¬ Mean P (fun a => f a = x)) (right : ∀ y, ¬ Mean Q (fun b => g b = y))
    (h : Mean P (fun a => Mean Q (fun b => R (f a) (g b)))) (s : ℕ) :
    RectangleOf R s := by
  obtain ⟨a,ha,t⟩ := large_distinct f left h s
  have all : ∀ᶠ b in (Q : Filter J), ∀ i, R (f (a i)) (g b) := eventually_all.mpr t
  obtain ⟨b,hb,u⟩ := large_distinct g right all s
  exact ⟨_,_,ha,hb,fun i j => u j i⟩

/-- A definition by a real block over M. Values on undefined inputs can
be assigned a default in the visible base. -/
structure DefinitionAt (D : StructureOn Lang W) (M : Set W) (V : Set X) (x : X) where
  n : ℕ
  args : Fin n → W
  value : (Fin n → W) → X
  gives : value args = x
  base : ∀ a, InBase M a → value a ∈ V
  fiber : ∀ y ∈ V, Over D M fun a => value a = y

variable {V : Set X} {x y : X}

theorem outside_image (a : DefinitionAt D M V x) (out : x ∉ V)
    {P : Ultrafilter (Fin a.n → W)} (hp : Traces D M a.args P) (z : X) :
    ¬ Mean P (fun v => a.value v = z) := by
  intro h
  obtain ⟨v,hv,e⟩ := (hp.1.and h).exists
  have hz : z ∈ V := e ▸ a.base v hv
  have hit := (hp.2 _ (a.fiber z hz)).mpr h
  exact out (a.gives ▸ (hit.symm ▸ hz : a.value a.args ∈ V))

theorem independent_rectangle (a : DefinitionAt D M V x) (b : DefinitionAt D M V y)
    (hx : x ∉ V) (hy : y ∉ V) (ind : IndependentOver D M a.args b.args)
    (R : X → X → Prop) (over : BinaryOver D M (fun u v => R (a.value u) (b.value v)))
    (e : R x y) (s : ℕ) : RectangleOf R s := by
  obtain ⟨P,Q,hp,hq,prod⟩ := ind
  apply product_rectangle a.value b.value R (outside_image a hx hp) (outside_image b hy hq) _ s
  apply (prod _ over).mp
  rwa [a.gives,b.gives]

def SameComponent (D : StructureOn Lang W) (M : Set W) (a b : W) :=
  ¬ IndependentOver D M (Point a) (Point b)

def SupportedBy (a : DefinitionAt D M V x) (u : W) :=
  ∀ i, a.args i ∉ M → SameComponent D M u (a.args i)

theorem separate_blocks (low : SingletonBounds K) (mem : K W D) (el : ElementaryBase D M)
    {a : DefinitionAt D M V x} {b : DefinitionAt D M V y} {u v : W}
    (hu : u ∉ M) (hv : v ∉ M) (sa : SupportedBy a u) (sb : SupportedBy b v)
    (diff : ¬ SameComponent D M u v) : IndependentOver D M a.args b.args := by
  apply cross_independence low mem el
  intro i j hi hj dep
  have rel := dependence_equivalence low mem el
  exact diff (rel.trans (show Depends D M ⟨u,hu⟩ ⟨_,hi⟩ from sa i hi)
    (rel.trans dep (rel.symm (show Depends D M ⟨v,hv⟩ ⟨_,hj⟩ from sb j hj))))

theorem unique_support (low : SingletonBounds K) (mem : K W D) (el : ElementaryBase D M)
    {a b : DefinitionAt D M V x} {u v : W} (hx : x ∉ V)
    (hu : u ∉ M) (hv : v ∉ M) (sa : SupportedBy a u) (sb : SupportedBy b v)
    (eq : BinaryOver D M fun z t => a.value z = b.value t) :
    SameComponent D M u v := by
  by_contra bad
  obtain ⟨l,r,li,_,yes⟩ := independent_rectangle a b hx hx
    (separate_blocks low mem el hu hv sa sb bad) Eq eq rfl 2
  exact (show (0 : Fin 2) ≠ 1 by decide) (li ((yes 0 0).trans (yes 1 0).symm))

def NoBicliques (H : Facts U B N X) := ∀ b, ∃ s, ¬ RectangleOf (H.binary b) s

theorem supported_path (low : SingletonBounds K) (mem : K W D) (el : ElementaryBase D M)
    (sparse : NoBicliques H) (A : ∀ x : {x // x ∉ V}, DefinitionAt D M V x.val)
    (S : {x // x ∉ V} → {u // u ∉ M}) (ok : ∀ z, SupportedBy (A z) (S z).val)
    (over : ∀ z w b, BinaryOver D M (fun u v => H.binary b ((A z).value u) ((A w).value v)))
    {r : ℕ} (hx : x ∉ V) (hy : y ∉ V)
    (path : Within (VisibleEdge H) (· ∉ V) x r y) :
    SameComponent D M (S ⟨x,hx⟩).val (S ⟨y,hy⟩).val := by
  have rel := dependence_equivalence low mem el
  have edge (z w) (b) (e : H.binary b z.val w.val) :
      Depends D M (S z) (S w) := by
    by_contra bad
    obtain ⟨s,h⟩ := sparse b
    exact h (independent_rectangle (A z) (A w) z.property w.property
      (separate_blocks low mem el (S z).property (S w).property (ok z) (ok w) bad)
      _ (over z w b) e s)
  change Depends D M _ _
  induction r generalizing y with
  | zero =>
    obtain ⟨_,rfl⟩ := path
    exact rel.refl _
  | succ r ih =>
    rcases path with h|⟨_,z,hz,_,b,e⟩
    · exact ih hy h
    have m := within_end hz
    apply rel.trans (ih m hz)
    exact e.elim (edge ⟨z,m⟩ ⟨y,hy⟩ b) (fun a => rel.symm (edge ⟨y,hy⟩ ⟨z,m⟩ b a))

theorem real_path (low : SingletonBounds K) (mem : K W D) (el : ElementaryBase D M)
    {G : Facts U B N W} (sparse : NoBicliques G)
    (over : ∀ b, BinaryOver D M (fun u v : Unit → W => G.binary b (u ()) (v ())))
    {r : ℕ} {u v : W} (hu : u ∉ M) (hv : v ∉ M)
    (path : Within (VisibleEdge G) (· ∉ M) u r v) : ¬ IndependentOver D M (Point u) (Point v) := by
  let A : ∀ x : {x // x ∉ M}, DefinitionAt D M M x.val := fun x =>
    ⟨1,fun _ => x.val,fun a => a 0,rfl,fun _ t => t 0,fun y hy =>
      ⟨Unit,inferInstance,.mark () 0,fun _ => {y},by simpa,
        fun _ => mem_singleton⟩⟩
  exact supported_path low mem el sparse A id (fun x _ _ => outside_dependent x.property)
    (fun _ _ b => over_pre (over b) (Sum.map (fun _ => 0) (fun _ => 0))) hu hv path

end SparseFO
