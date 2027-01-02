module
public import SparseFO.Regions
public import SparseFO.ProfileTransfer

@[expose] public section
open Filter Finset
open scoped Classical
namespace SparseFO

variable {L T : ℕ → Type} {W Y X Z : Type} {D : StructureOn L W} {M : Set W}
  {E : StructureOn T Y} {N : Set Y} {C : Chart D M X} {F : Chart D M Z}
  {s : StreamIndex → Y} {P : StreamIndex → Ultrafilter Y}

/-- The real sort in a tagged full language. The projection may use a
fixed real base element on the other tags. Tests on real representatives
are read with real quantifiers restricted to this sort. -/
structure RealPart (D : StructureOn L W) (M : Set W) (E : StructureOn T Y) (N : Set Y) where
  read : Y → W
  surj : Function.Surjective read
  base : ∀ x ∈ N, read x ∈ M
  test : ∀ {I : Type} [Finite I] {R : (I → W) → Prop},
    Over D M R → Over E N (fun a => R (read ∘ a))

variable (d : RealPart D M E N)

theorem read_two {I J : Type} [Finite I] [Finite J]
    {R : (I → W) → (J → W) → Prop} (h : BinaryOver D M R) :
    BinaryOver E N (fun a b => R (d.read ∘ a) (d.read ∘ b)) := d.test h

def ReadChart (C : Chart D M X) : Chart E N X where
  slot := C.slot
  read := fun a => C.read (d.read ∘ a)
  onto := by
    intro x
    obtain ⟨a,rfl⟩ := C.onto x
    choose b h using fun i => d.surj (a i)
    exact ⟨b,congrArg C.read (funext h)⟩
  kernel := read_two d C.kernel

theorem stream_trace (el : ElementaryBase E N) (h : FullStream E N s P) {i : StreamIndex}
    {f : (Unit → Y) → X} (hf : Spells (ReadChart d C) f) :
    ImageTrace C (f (Point (s i))) ((P i).map (fun y => f (Point y))) := by
  constructor
  · simp only [Mean,Ultrafilter.coe_map,eventually_map]
    apply Eventually.mono (h.1.1 i)
    intro y hy
    obtain ⟨a,ha,t⟩ := spelling_base el hf (show InBase N (Point y) from fun _ => hy)
    exact ⟨d.read ∘ a,fun j => d.base _ (ha j),t⟩
  intro R hr
  simp only [Mean,Ultrafilter.coe_map,eventually_map]
  apply axis_type h i.1 i.2 (T := fun y => R (f (Point y)))
  exact over_pre (spelling_one (R := R) hf (d.test hr)) (fun _ => ())

theorem stream_images (el : ElementaryBase E N) (h : FullStream E N s P)
    {i j : StreamIndex} (ne : i ≠ j)
    {f : (Unit → Y) → X} {g : (Unit → Y) → Z}
    (hf : Spells (ReadChart d C) f) (hg : Spells (ReadChart d F) g) :
    ImageIndependent C F (f (Point (s i))) (g (Point (s j))) := by
  refine ⟨_,_,stream_trace d el h hf,stream_trace d el h hg,fun R hr => ?_⟩
  simp only [Mean,Ultrafilter.coe_map,eventually_map]
  have test := spelling_test (R := R) hf hg (read_two d hr)
  let r := fun (u v : Fin 1 → Y) => R (f (Point (u 0))) (g (Point (v 0)))
  have ok : BinaryOver E N r := over_slice (A := Fin 1 ⊕ Fin 1) test (fun _ => .inl 0) (fun _ => .inr 0)
  exact h.2 1 1 (fun _ => i) (fun _ => j) (fun _ _ _ => Subsingleton.elim ..)
    (fun _ _ _ => Subsingleton.elim ..) (fun _ _ => ne) r ok

theorem stream_regions [Nonempty W] {I B U V A : Type} {S : I → Type}
    {G : Facts Empty B Empty (Σ i, S i)} {H : Facts U B V A} {Z : Set A}
    {v : StreamIndex → A} {K : Structures L} {atlas : Atlas D M S}
    (low : SingletonBounds K) (mem : K W D) (el : ElementaryBase D M)
    (allow : ∀ z, AllowedPoint D M (atlas z) z.2) (sparse : NoBicliques G)
    (fo : VisibleFO atlas G) (e : A → Σ i, S i)
    (edge : ∀ u w, VisibleEdge H u w → VisibleEdge G (e u) (e w))
    (off : ∀ u, u ∉ Z → OffModel atlas (e u))
    (elem : ElementaryBase E N) (h : FullStream E N s P)
    (name : ∀ i, ∃ f, Spells (ReadChart d (atlas (e (v i)))) f ∧ f (Point (s i)) = (e (v i)).2) :
    DistinctRegions H Z v := by
  apply distinct_regions low mem el allow sparse fo e edge off
  intro i j ne
  obtain ⟨f,hf,t⟩ := name i
  obtain ⟨g,hg,u⟩ := name j
  simpa only [t,u] using stream_images d elem h ne hf hg

end SparseFO
