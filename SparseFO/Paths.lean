module
public import SparseFO.Presentations

@[expose] public section
namespace SparseFO

variable {L : ℕ → Type} {W I U B N : Type} {D : StructureOn L W} {M : Set W}
  {K : Structures L} {X : I → Type} {G : Facts U B N (Σ i, X i)}

/-- Empty tags require no choice of an element or representative. -/
abbrev Atlas (D : StructureOn L W) (M : Set W) (X : I → Type) :=
  ∀ x : Σ i, X i, Chart D M (X x.1)

def OffModel (C : Atlas D M X) (x : Σ i, X i) := x.2 ∉ Resident (C x)

def VisibleFO (C : Atlas D M X) (G : Facts U B N (Σ i, X i)) :=
  ∀ x y b, ReadsTwo (C x) (C y) (fun a c => G.binary b ⟨x.1,a⟩ ⟨y.1,c⟩)

theorem restrict_rectangle {i j : I} {R : (Σ i, X i) → (Σ i, X i) → Prop} {s : ℕ}
    (h : RectangleOf (fun a c => R ⟨i,a⟩ ⟨j,c⟩) s) : RectangleOf R s := by
  obtain ⟨p,q,hp,hq,e⟩ := h
  exact ⟨fun n => ⟨_,p n⟩,fun n => ⟨_,q n⟩,
    fun _ _ eq => hp (by simpa using eq),fun _ _ eq => hq (by simpa using eq),e⟩

theorem path_transport (low : SingletonBounds K) (mem : K W D) (el : ElementaryBase D M)
    {C : Atlas D M X} (allow : ∀ z, AllowedPoint D M (C z) z.2)
    (sparse : NoBicliques G) (defn : VisibleFO C G)
    {x y : Σ i, X i} {n : ℕ} (walk : Within (VisibleEdge G) (OffModel C) x n y)
    {u : Outside M} (support : Supports (C x) x.2 u) :
    Supports (C y) y.2 u := by
  have edge (z w : Σ i, X i) (hz : OffModel C z) (hw : OffModel C w)
      {v t : Outside M} (a : Supports (C z) z.2 v) (c : Supports (C w) w.2 t)
      (b) (e : G.binary b z w) : Depends D M v t := by
    by_contra bad
    obtain ⟨s,h⟩ := sparse b
    have ind := different_independent low mem el a c bad
    exact h (restrict_rectangle (i := z.1) (j := w.1)
      (image_rectangle ind hz hw (defn z w b) e s))
  induction n generalizing y with
  | zero =>
    obtain ⟨_,rfl⟩ := walk
    exact support
  | succ n ih =>
    rcases walk with h|⟨hy,z,path,_,b,e⟩
    · exact ih h
    have hz := within_end path
    obtain ⟨t,ht⟩ := allowed_covered low mem el (allow y) hy
    apply supports_congr low mem el ht
    rcases e with e|e
    · exact (dependence_equivalence low mem el).symm (edge z y hz hy (ih path) ht b e)
    exact edge y z hy hz ht (ih path) b e

theorem paths_off_model [Nonempty W] (low : SingletonBounds K) (mem : K W D)
    (el : ElementaryBase D M) {C : Atlas D M X} (allow : ∀ z, AllowedPoint D M (C z) z.2)
    (sparse : NoBicliques G) (defn : VisibleFO C G)
    {x y : Σ i, X i} {n : ℕ} (walk : Within (VisibleEdge G) (OffModel C) x n y) :
    (∃ u, Supports (C x) x.2 u ∧ Supports (C y) y.2 u) ∧
    (∀ u, Supports (C x) x.2 u ↔ Supports (C y) y.2 u) ∧
    ¬ ImageIndependent (C x) (C y) x.2 y.2 := by
  have hx : OffModel C x := by
    clear defn sparse
    induction n generalizing y with
    | zero => exact walk.1
    | succ n ih =>
      rcases walk with w|⟨_,z,w,_⟩ <;> exact ih w
  have hy := within_end walk
  obtain ⟨u,a⟩ := allowed_covered low mem el (allow x) hx
  have tr := fun {v} => path_transport low mem el allow sparse defn walk (u := v)
  have b := tr a
  refine ⟨⟨u,a,b⟩,fun v => ⟨tr,fun h => supports_congr low mem el a
    (support_unique low mem el b h hy)⟩,?_⟩
  exact fun ind => (support_iff low mem el a b hx hy).mp ind
    ((dependence_equivalence low mem el).refl _)

end SparseFO
