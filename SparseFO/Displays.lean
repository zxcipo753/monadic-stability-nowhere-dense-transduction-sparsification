module
public import SparseFO.Paths
public import SparseFO.History

@[expose] public section
open Filter Finset
open scoped Classical
namespace SparseFO

/-- Fixed formulas on representatives. Invalid codes fail the equality
test even against themselves. A finite sum of sorts uses one tag per
sort and can pad the shorter representative blocks with unused entries. -/
structure GraphCode (L : ℕ → Type) (I A : Type) where
  equal : I → I → Bare L (A ⊕ A)
  edge : I → I → Bare L (A ⊕ A)

variable {L : ℕ → Type} {I A B Y : Type} {F : GraphCode L I A} {D : StructureOn L Y}

/-- The graph decoded from the uniform formulas in a model. Only the
binary facts are relevant to the underlying graph. -/
structure Display (F : GraphCode L I A) (B : Type) (D : StructureOn L Y) where
  sort : I → Type
  graph : Facts Empty B Empty (Σ i, sort i)
  presents : I → (A → Y) → (Σ i, sort i) → Prop
  onto : ∀ x, ∃ i a, presents i a x
  single : ∀ i a x y, presents i a x → presents i a y → x = y
  equal : ∀ i j a b, Interp D (F.equal i j) (Sum.elim a b) ↔
    ∃ x, presents i a x ∧ presents j b x
  edge : ∀ i j a b x y, presents i a x → presents j b y →
    (Interp D (F.edge i j) (Sum.elim a b) ↔ VisibleEdge graph x y)

abbrev Nodes (V : Display F B D) := Σ i, V.sort i

def RealizesCharts (V : Display F B D) {M : Set Y} (C : Atlas D M V.sort) :=
  ∀ i x, BinaryOver D M fun a b => V.presents i a ⟨x.1,(C x).read b⟩

def SparseDisplay (V : Display F B D) :=
  NoBicliques V.graph ∧ ∀ M, ElementaryBase D M → ∃ C : Atlas D M V.sort,
    RealizesCharts V C ∧ (∀ z, AllowedPoint D M (C z) z.2) ∧ VisibleFO C V.graph

variable {M : Set Y} {V : Display F B D} {C : Atlas D M V.sort}

theorem presented_name (el : ElementaryBase D M) (hc : RealizesCharts V C)
    {i : I} {a : A → Y} {x : Nodes V} (p : V.presents i a x) :
    ∃ f, Spells (C x) f ∧ f a = x.2 := by
  apply isolate_name el (R := fun v z => V.presents i v ⟨x.1,z⟩) (hc i x)
  intro z
  constructor
  · intro h
    have e := V.single i a x _ p h
    cases x
    simpa using e
  rintro rfl
  exact p

theorem presented_base [Finite A] (el : ElementaryBase D M) (hc : RealizesCharts V C)
    {i : I} {a : A → Y} {x : Nodes V} (p : V.presents i a x) (base : x.2 ∈ Resident (C x)) :
    ∃ b, InBase M b ∧ V.presents i b x := by
  obtain ⟨v,hv,e⟩ := base
  have rel : Over D M (fun w => V.presents i w x) := by
    have h : Over D M (fun w => V.presents i w ⟨x.1,(C x).read v⟩) :=
      over_fix (binary_flip (hc i x)) id hv
    rwa [e] at h
  exact el _ _ rel ⟨a,p⟩

theorem presented_independent [Finite A] (el : ElementaryBase D M) (hc : RealizesCharts V C)
    {i j : I} {a b : A → Y} {x y : Nodes V} (p : V.presents i a x) (q : V.presents j b y)
    (ind : IndependentOver D M a b) : ImageIndependent (C x) (C y) x.2 y.2 := by
  obtain ⟨f,hf,ef⟩ := presented_name el hc p
  obtain ⟨g,hg,eg⟩ := presented_name el hc q
  simpa only [ef,eg] using image_independent el hf hg ind

variable {W : TrialStage → Type} {U : Ultrafilter TrialPlace} {H : ∀ s, StructureOn L (W s)}
  {G : ∀ s, Display F B (H s)} {Z : Display F B (HistoryModel H U)}

abbrev SectionOf (G : ∀ s, Display F B (H s)) := ∀ w : TrialPlace, Nodes (G w.stage)
abbrev TupleOf (W : TrialStage → Type) (A : Type) := ∀ w : TrialPlace, A → W w.stage

def RepresentsLimit (G : ∀ s, Display F B (H s)) (Z : Display F B (HistoryModel H U))
    (x : SectionOf G) (z : Nodes Z) :=
  ∃ (i : I) (a : TupleOf W A), Z.presents i (EmbedTuple U (W := FamilyAt W) a) z ∧
    Mean U (fun w => (G w.stage).presents i (a w) (x w))

theorem mean_finite [Finite I] {T : Type} (V : Ultrafilter T) (f : T → I) :
    ∃ i, Mean V fun t => f t = i :=
  (finite_mean_exists V (fun i t => f t = i)).mpr (Eventually.of_forall fun _ => ⟨_,rfl⟩)

variable [∀ s, Nonempty (W s)]

theorem node_limit [Finite I] (G : ∀ s, Display F B (H s)) (Z : Display F B (HistoryModel H U))
    (x : SectionOf G) (a : TupleOf W A) (given : ∀ w, ∃ i, (G w.stage).presents i (a w) (x w)) :
    ∃ z, RepresentsLimit G Z x z ∧ ∃ i, Z.presents i (EmbedTuple U (W := FamilyAt W) a) z := by
  choose t ht using given
  obtain ⟨i,hi⟩ := mean_finite U t
  have e : Mean U (fun w => (G w.stage).presents i (a w) (x w)) :=
    Eventually.mono hi fun w eq => eq ▸ ht w
  let _ : ∀ w : TrialPlace, Nonempty (FamilyAt W w) := fun w => inferInstanceAs (Nonempty (W w.stage))
  have test := interp_two (W := FamilyAt W) (D := fun w => H w.stage) U (F.equal i i) a a
  obtain ⟨z,hz,_⟩ := (Z.equal i i _ _).mp (test.mpr (Eventually.mono e fun w p =>
    ((G w.stage).equal i i _ _).mpr ⟨x w,p,p⟩))
  exact ⟨z,⟨i,a,hz,e⟩,i,hz⟩

theorem limit_exists [Finite I] (G : ∀ s, Display F B (H s)) (Z : Display F B (HistoryModel H U))
    (x : SectionOf G) : ∃ z, RepresentsLimit G Z x z := by
  choose t a h using fun w => (G w.stage).onto (x w)
  obtain ⟨z,hz,_⟩ := node_limit G Z x a (fun w => ⟨_,h w⟩)
  exact ⟨z,hz⟩

theorem limit_equal {x y : SectionOf G} {z t : Nodes Z}
    (a : RepresentsLimit G Z x z) (b : RepresentsLimit G Z y t)
    (same : Mean U (fun w => x w = y w)) : z = t := by
  obtain ⟨i,p,hp,ep⟩ := a
  obtain ⟨j,q,hq,eq⟩ := b
  let _ : ∀ w : TrialPlace, Nonempty (FamilyAt W w) := fun w => inferInstanceAs (Nonempty (W w.stage))
  have test := interp_two (W := FamilyAt W) (D := fun w => H w.stage) U (F.equal i j) p q
  obtain ⟨v,u,r⟩ := (Z.equal i j _ _).mp (test.mpr
    (Eventually.mono (Eventually.and ep (Eventually.and eq same)) fun w g =>
      ((G w.stage).equal i j _ _).mpr ⟨x w,g.1,g.2.2.symm ▸ g.2.1⟩))
  exact (Z.single _ _ _ _ hp u).trans (Z.single _ _ _ _ r hq)

theorem limit_edge {x y : SectionOf G} {z t : Nodes Z}
    (a : RepresentsLimit G Z x z) (b : RepresentsLimit G Z y t)
    (edge : Mean U (fun w => VisibleEdge (G w.stage).graph (x w) (y w))) :
    VisibleEdge Z.graph z t := by
  obtain ⟨i,p,hp,ep⟩ := a
  obtain ⟨j,q,hq,eq⟩ := b
  let _ : ∀ w : TrialPlace, Nonempty (FamilyAt W w) := fun w => inferInstanceAs (Nonempty (W w.stage))
  have test := interp_two (W := FamilyAt W) (D := fun w => H w.stage) U (F.edge i j) p q
  exact (Z.edge _ _ _ _ _ _ hp hq).mp (test.mpr
    (Eventually.mono (Eventually.and ep (Eventually.and eq edge)) fun w g =>
      ((G w.stage).edge _ _ _ _ _ _ g.1 g.2.1).mpr g.2.2))

end SparseFO
