module
public import SparseFO.Reductions

@[expose] public section
open Filter Function
open scoped Classical
namespace SparseFO

variable {L T : ℕ → Type} {X W I J : Type} {D : StructureOn L X} {M : Set X}

def ApartAt (D : StructureOn L X) (M : Set X) (x y : X) :=
  IndependentOver D M (Point x) (Point y)

/-- Point separation and passage to finite blocks, without any new
marking assumption on interpreted sorts. -/
structure Splits (D : StructureOn L X) (M : Set X) : Prop where
  sym : ∀ {x y}, ApartAt D M x y → ApartAt D M y x
  split : ∀ {x y}, ApartAt D M x y → ∀ z, ApartAt D M x z ∨ ApartAt D M y z
  join : ∀ {I J : Type} [Finite I] [Finite J] (v : I → X) (w : J → X),
    (∀ i j, ApartAt D M (v i) (w j)) → IndependentOver D M v w

theorem real_splits {K : Structures L} (low : SingletonBounds K) (mem : K X D)
    (el : ElementaryBase D M) : Splits D M := by
  refine ⟨fun h => independent_symm low mem h,?_,?_⟩
  · intro x y h z
    rcases add_one_real low mem el _ _ z h with u|u
    · exact Or.inr (independent_symm low mem (independent_pre u Sum.inl id))
    exact Or.inl (independent_pre u id Sum.inl)
  intro I J _ _ v w h
  exact cross_independence low mem el v w (fun i j _ _ g => g (h i j))

theorem reverse_blocks [Finite I] [Finite J] (law : Splits D M)
    {v : I → X} {w : J → X} (h : IndependentOver D M v w) : IndependentOver D M w v :=
  law.join _ _ fun i j => law.sym (independent_pre h (fun _ => j) (fun _ => i))

variable {E : StructureOn T W} {Z : Set W} {C : Chart E Z X}

/-- A chart of the tagged universe. The two translation directions
correspond to reading real tests in the full language and eliminating
the interpreted sorts in a full test. -/
structure InterpretedBase (D : StructureOn L X) (M : Set X) (C : Chart E Z X) where
  real : RealPart E Z D M
  graph : Spells (ReadChart real C) (fun v : Unit → X => v ())
  base : Resident C = M
  allowed : ∀ x, AllowedPoint E Z C x
  pull : ∀ {I : Type} [Finite I] {R : (I → X) → Prop}, Over D M R →
    ReadsOne (TupleChart (fun _ : I => C)) R

variable (d : InterpretedBase D M C)

include d in
theorem interpreted_pair {x y : X} (h : ApartAt D M x y) : ImageIndependent C C x y := by
  obtain ⟨p,q,hp,hq,g⟩ := h
  have one {x} {p} (t : Traces D M (Point x) p) : ImageTrace C x (p.map (· ())) := by
    constructor
    · rw [d.base]
      exact show Mean p (fun v => v () ∈ M) from t.1.mono fun _ hv => hv ()
    intro R hr
    exact t.2 _ (spelling_one (R := R) d.graph (d.real.test hr))
  refine ⟨_,_,one hp,one hq,fun R hr => ?_⟩
  exact g _ (spelling_test (R := R) d.graph d.graph (read_two d.real hr))

include d in
theorem interpreted_blocks [Finite I] [Finite J] {v : I → X} {w : J → X}
    (h : ImageIndependent (TupleChart fun _ : I => C) (TupleChart fun _ : J => C) v w) :
    IndependentOver D M v w := by
  obtain ⟨p,q,hp,hq,g⟩ := h
  have one {I : Type} [Finite I] {a : I → X} {p}
      (t : ImageTrace (TupleChart fun _ : I => C) a p) : Traces D M a p := by
    refine ⟨Eventually.mono t.1 ?_,fun _ hr => t.2 _ (d.pull hr)⟩
    rintro _ ⟨u,hu,rfl⟩ i
    rw [← d.base]
    exact ⟨_,fun j => hu ⟨i,j⟩,rfl⟩
  refine ⟨p,q,one hp,one hq,fun R hr => g R ?_⟩
  let f : (Σ _ : I ⊕ J, C.slot) → (Σ _ : I, C.slot) ⊕ (Σ _ : J, C.slot) :=
    fun z => Sum.elim (fun i => .inl ⟨i,z.2⟩) (fun j => .inr ⟨j,z.2⟩) z.1
  exact over_pre (d.pull hr) f

include d in
theorem interpreted_splits [Nonempty W] {K : Structures T} (low : SingletonBounds K)
    (mem : K W E) (el : ElementaryBase E Z) : Splits D M := by
  have mix {I J : Type} [Finite I] [Finite J] (v : I → X) (w : J → X)
      (dis : ∀ i j, v i ∉ M → w j ∉ M → ∀ u, Supports C (v i) u → ¬ Supports C (w j) u) :
      IndependentOver D M v w := by
    refine interpreted_blocks d (disjoint_supports low mem el (v := v) (w := w)
      (fun i => d.allowed (v i)) (fun j => d.allowed (w j)) ?_)
    rwa [d.base]
  have dis {x y} (h : ApartAt D M x y) (hx : x ∉ M) (hy : y ∉ M)
      {u} (s : Supports C x u) (t : Supports C y u) : False :=
    independent_different low mem el s t (by rwa [d.base]) (by rwa [d.base])
      (interpreted_pair d h) ((dependence_equivalence low mem el).refl u)
  have one {x y} (h : ¬ ApartAt D M x y) :
      ∃ u, x ∉ M ∧ y ∉ M ∧ Supports C x u ∧ Supports C y u := by
    by_contra no
    exact h (mix (Point x) (Point y) fun _ _ a b u s t => no ⟨u,a,b,s,t⟩)
  refine ⟨fun h => mix _ _ (fun _ _ a b _ s t => dis h b a t s),?_,
    fun v w h => mix v w (fun i j a b _ => dis (h i j) a b)⟩
  intro x y h z
  by_contra! no
  obtain ⟨u,hx,hz,s,t⟩ := one no.1
  obtain ⟨v,hy,_,r,k⟩ := one no.2
  exact dis h hx hy s (supports_congr low mem el r
    (support_unique low mem el k t (by rwa [d.base])))

end SparseFO
