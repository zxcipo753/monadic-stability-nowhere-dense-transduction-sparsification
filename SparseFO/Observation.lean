module
public import SparseFO.Preparation

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO

/-- All formulas and tags here are fixed across the compared models.
The private formula for lists need not be visible. -/
structure Observation (L T : ℕ → Type) (U B I : Type) where
  view : View L T
  un : U → T 1
  bi : B → T 2
  role : I → Bare L Unit
  tag : I → U
  relation : Bare L I
  n : ℕ
  args : Fin n → I
  answer : Sentence U B Empty n
  k : ℕ
  l : ℕ
  lists : I → Bare L (Fin k ⊕ Unit)

variable {L T : ℕ → Type} {U B I X Y : Type} {n : ℕ} (o : Observation L T U B I)

def ExpansionOf (D : StructureOn L X) : Expansion L T := ⟨X,D,o.view⟩

def VisibleTest : {n : ℕ} → Sentence U B Empty n → Bare T (Fin n)
  | _,.eq i j => .eq i j
  | _,.unary u i => .atom (o.un u) (fun _ => i)
  | _,.binary b i j => .atom (o.bi b) (fun k => if k = 0 then i else j)
  | _,.bit z => z.elim
  | _,.neg f => .neg (VisibleTest f)
  | _,.conj f g => .conj (VisibleTest f) (VisibleTest g)
  | _,.ex f => .ex (I := Unit) (.subst id (Fin.cases (.inl ()) Sum.inr) (VisibleTest f))

def Records (D : StructureOn L X) : Facts U B Empty X where
  unary u x := Interp D (o.view.rel _ (o.un u)) (fun _ => x)
  binary b x y := Interp D (o.view.rel _ (o.bi b)) (fun j => if j = 0 then x else y)
  bit := Empty.elim

def OutputTest (D : StructureOn L X) (x : I → X) :=
  Expressed (ExpansionOf o D) (VisibleTest o o.answer) (x ∘ o.args)

def OnRoles (D : StructureOn L X) (x : I → X) :=
  ∀ i, Interp D (o.role i) (Point (x i))

def PresentedBy (D : StructureOn L X) (i : I) (a : Fin o.k → X) (z : X) :=
  Interp D (o.lists i) (Sum.elim a (Point z))

def OnTag (D : StructureOn L X) (i : I) (z : X) := (Records o D).unary (o.tag i) z

def Public (D : StructureOn L X) := PublicSet (ExpansionOf o D)

variable [DecidableEq I]

/-- Semantic encoding conditions. The relation is extended by false
outside the indicated sorts. Only nonempty promoted sets are read. -/
structure Encodes (D : StructureOn L X) : Prop where
  publicRole : ∀ i y, Interp D (o.role i) (Point y) → y ∈ Public o D
  original : ∀ i y, Interp D (o.role i) (Point y) → ¬ OnTag o D i y
  guarded : ∀ x, Interp D o.relation x → OnRoles o D x
  sparse : NoBicliques (Records o D)
  room : 2*(o.l^2+o.l) < o.k
  height : ∀ i, ¬ Ladder (fun w y => Interp D o.relation (update y i w)) (o.l+1)
  tag : ∀ i a z, PresentedBy o D i a z → z ∈ Public o D ∧ OnTag o D i z
  names : ∀ i (a : Presentation (X := fun _ : I => X) (Interp D o.relation) i o.k o.l),
    (∀ j, Interp D (o.role i) (Point (a.val j))) → ∃ z, PresentedBy o D i a.val z
  reps : ∀ i z, z ∈ Public o D → OnTag o D i z → ∃ a, PresentedBy o D i a z
  valid : ∀ i a z, PresentedBy o D i a z →
    Injective a ∧ Valid o.l (X := fun _ : I => X) (Interp D o.relation) i a
  correct : ∀ x, InBase (Public o D) x → ∀ t : List I, t.Nodup → t ≠ [] →
    (∀ i, i ∈ t ↔ OnTag o D i (x i)) → ∀ u : Lists (fun _ : I => X) o.k,
    (∀ i ∈ t, PresentedBy o D i (u i) (x i)) →
    (OutputTest o D x ↔ Eval (Interp D o.relation) u t x)

omit [DecidableEq I] in
theorem record_formula (D : StructureOn L X) (b : B) (M : Set X) :
    PairTest D M ((Records o D).binary b) := by
  let f : Fin 2 → TwoRoles := fun j => if j = 0 then .inl () else .inr ()
  apply over_congr (over_pre (bare_over D (o.view.rel _ (o.bi b)) M) f)
  intro a
  have eq : a ∘ f = fun j : Fin 2 => if j = 0 then a (.inl ()) else a (.inr ()) := by
    funext j; simp [f,apply_ite a]
  rw [eq]
  exact Iff.rfl

omit [DecidableEq I] in
theorem output_over (D : StructureOn L X) (M : Set X) : Over D M (OutputTest o D) :=
  over_pre (bare_over D (Relative o.view (VisibleTest o o.answer)) M) o.args

end SparseFO
