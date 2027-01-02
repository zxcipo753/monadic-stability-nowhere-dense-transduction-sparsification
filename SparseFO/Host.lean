module
public import SparseFO.Joint
public import SparseFO.Applications

@[expose] public section
open scoped Classical
namespace SparseFO

variable {X Y P U B N : Type} {E : X → X → Prop} {R : Y → Y → Prop} {r n : ℕ}

def PartImage (f : X → Y) (S : X → Prop) (y : Y) := ∃ x, S x ∧ f x = y

theorem project_walk (f : X → Y) (edge : ∀ x y, E x y → f x = f y ∨ R (f x) (f y))
    {S : X → Prop} {x y : X} (walk : Within E S x r y) :
    Within R (PartImage f S) (f x) r (f y) := by
  induction r generalizing y with
  | zero => exact ⟨⟨x,walk.1,rfl⟩,congrArg f walk.2⟩
  | succ r ih =>
    rcases walk with h|⟨hy,z,hz,e⟩
    · exact Or.inl (ih h)
    rcases edge _ _ e with eq|rel
    · exact Or.inl (eq ▸ ih hz)
    exact Or.inr ⟨⟨_,hy,rfl⟩,_,ih hz,rel⟩

theorem project_minor (f : X → Y) (p : X → P)
    (sep : ∀ x y, f x = f y → p x = p y → x = y)
    (edge : ∀ x y, E x y → f x = f y ∨ R (f x) (f y)) (h : CliqueMinor E r n) :
    ProjectedMinor R P r n := by
  obtain ⟨S,c,cen,dis,walk,touch⟩ := h
  let A := fun i => PartImage f (S i)
  let l := fun i y (h : A i y) => p (Classical.choose h)
  refine ⟨A,f ∘ c,l,fun i => ⟨_,cen i,rfl⟩,?_,?_,?_⟩
  · intro i j y hi hj eq
    have a := Classical.choose_spec hi
    have b := Classical.choose_spec hj
    have same := sep _ _ (a.2.trans b.2.symm) eq
    exact dis _ _ _ a.1 (same.symm ▸ b.1)
  · rintro i _ ⟨x,hx,rfl⟩
    exact project_walk f edge (walk i x hx)
  intro i j ne
  obtain ⟨x,y,a,b,e⟩ := touch i j ne
  exact ⟨_,_,⟨_,a,rfl⟩,⟨_,b,rfl⟩,edge _ _ e⟩

theorem minor_order {m : ℕ} (le : m ≤ n) (h : CliqueMinor E r n) : CliqueMinor E r m := by
  obtain ⟨S,c,cen,dis,walk,touch⟩ := h
  let f := Fin.castLE le
  have inj : Function.Injective f := fun _ _ e => Fin.ext (congrArg (fun i : Fin n => i.val) e)
  exact ⟨S ∘ f,c ∘ f,fun i => cen _,fun _ _ _ a b => inj (dis _ _ _ a b),
    fun i => walk _,fun _ _ ne => touch _ _ (inj.ne ne)⟩

def ForgetPort (d : X) : Vertex B X → X
  | .base x | .left _ x | .right _ x => x
  | .marker => d

abbrev PortLabels (B : Type) := Option (Option (Bool × B))

def PortOf : Vertex B X → PortLabels B
  | .base _ => some none
  | .left b _ => some (some (false,b))
  | .right b _ => some (some (true,b))
  | .marker => none

theorem port_injective (d : X) (x y : Vertex B X)
    (a : ForgetPort d x = ForgetPort d y) (b : PortOf x = PortOf y) : x = y := by
  cases x <;> cases y <;> simp_all [ForgetPort,PortOf]

theorem port_edge (d : X) (G : Facts U B N X) (x y : Vertex B X) (e : Edge G x y) :
    ForgetPort d x = ForgetPort d y ∨ VisibleEdge G (ForgetPort d x) (ForgetPort d y) := by
  by_cases h : ForgetPort d x = ForgetPort d y
  · exact Or.inl h
  refine Or.inr ⟨h,?_⟩
  cases x <;> cases y <;> simp only [Edge,ForgetPort] at e h ⊢ <;>
    first | contradiction | exact (h e.symm).elim | exact ⟨_,Or.inl e.2⟩ | exact ⟨_,Or.inr e.2⟩

theorem empty_host [IsEmpty X] (G : Facts U B N X) (r : ℕ) :
    (∀ x : Vertex B X, x = .marker) ∧ ¬ CliqueMinor (Edge G) r 2 := by
  have all (x : Vertex B X) : x = .marker := by cases x <;> first | rfl | exact isEmptyElim ‹X›
  refine ⟨all,?_⟩
  rintro ⟨_,_,_,_,_,touch⟩
  obtain ⟨x,y,_,_,e⟩ := touch 0 1 (by decide)
  rw [all x,all y] at e
  exact e

theorem graph_minor (G : Facts U B N X) (h : CliqueMinor (Edge G) r (n+2)) :
    ProjectedMinor (VisibleEdge G) (PortLabels B) r n := by
  cases isEmpty_or_nonempty X with
  | inl => exact ((empty_host G r).2 (minor_order (by omega) h)).elim
  | inr a =>
    obtain ⟨d⟩ := a
    exact project_minor (ForgetPort d) PortOf (port_injective d) (port_edge d G)
      (minor_order (by omega) h)

variable {L : ℕ → Type} {I A : Type}

def WithData (G : Facts Empty B Empty X) (u : U → X → Prop) (z : N → Prop) : Facts U B N X :=
  ⟨u,G.binary,z⟩

theorem graph_representation [Finite I] [Finite A] [Finite B]
    (h : LadderBook L) (F : GraphCode L I A)
    (V : ∀ (X : Type) (D : StructureOn L X), Gamma h X D → Display F B D)
    (sparse : ∀ X D d, SparseDisplay (V X D d)) (r : ℕ) :
    ∃ n, (∀ X D d, ∀ u : U → Nodes (V X D d) → Prop, ∀ z : N → Prop,
      let G := WithData (V X D d).graph u z
      Simple (Edge G) ∧ ¬ CliqueMinor (Edge G) r n ∧
      (∀ t v, Mark G (.data t) v ↔ ∃ x, v = .base x ∧ G.unary t x) ∧
      (∀ m (p : Sentence U B N m) a, Sat (GraphHost G) (Compile p) (Vertex.base ∘ a) ↔ Sat G p a)) ∧
      ∀ G : Facts U B N Empty, Simple (Edge G) ∧ ¬ CliqueMinor (Edge G) r n ∧
        (∀ v, v = (Vertex.marker : Vertex B Empty)) ∧
        (∀ m (p : Sentence U B N m) a, Sat (GraphHost G) (Compile p) (Vertex.base ∘ a) ↔ Sat G p a) := by
  obtain ⟨b,ban⟩ := projected_sparsity (PortLabels B) h F V sparse r
  refine ⟨b+2,fun X D d u z => ?_,fun G =>
    ⟨graph_simple G,fun m => (empty_host G r).2 (minor_order (by omega) m),
      (empty_host G r).1,fun _ => compile_correct G⟩⟩
  let G := WithData (V X D d).graph u z
  exact ⟨graph_simple G,fun m => ban X D d (graph_minor G m),graph_domain G,fun _ => compile_correct G⟩

end SparseFO
