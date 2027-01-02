module
public import SparseFO.ShortCycles
public import SparseFO.WordHeight

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO

variable {X : Type} {E : X → X → Prop} {d n : ℕ}

abbrev LeafSpace (d : ℕ) (X : Type) := X ⊕ (Fin d × X)

def LeafEdge (d : ℕ) (E : X → X → Prop) : LeafSpace d X → LeafSpace d X → Prop
  | .inl x,.inl y => E x y
  | .inl x,.inr y => x = y.2
  | .inr x,.inl y => y = x.2
  | .inr _,.inr _ => False

def Parent : LeafSpace d X → X := Sum.elim id Prod.snd

theorem leaf_simple (s : Simple E) (d : ℕ) : Simple (LeafEdge d E) := by
  constructor
  · rintro (x|x)
    · exact s.1 x
    exact id
  rintro (x|x) (y|y)
  · exact s.2 _ _
  all_goals exact id

theorem leaf_unique {x : Fin d × X} {z : LeafSpace d X}
    (h : LeafEdge d E (.inr x) z) : z = .inl x.2 := by
  cases z with
  | inl z => exact congrArg Sum.inl h
  | inr z => exact False.elim h

theorem leaf_fixed {x : Fin d × X} {z y : LeafSpace d X} (g : z = .inl x.2)
    (h : Within (LeafEdge d E) (· ≠ z) (.inr x) n y) : y = .inr x := by
  induction n generalizing y with
  | zero => exact h.2.symm
  | succ n ih =>
    rcases h with h|⟨a,w,t,e⟩
    · exact ih h
    have eq := ih t
    subst w
    exact (a ((leaf_unique e).trans g.symm)).elim

theorem parent_path {x z : X} {y : LeafSpace d X} (out : x ≠ z)
    (h : Within (LeafEdge d E) (· ≠ .inl z) (.inl x) n y) :
    Within E (· ≠ z) x n (Parent y) := by
  induction n generalizing y with
  | zero => rw [← h.2]; exact ⟨out,rfl⟩
  | succ n ih =>
    rcases h with h|⟨a,w,t,e⟩
    · exact Or.inl (ih h)
    have r := ih t
    cases w with
    | inr w =>
      rw [leaf_unique e]
      exact Or.inl r
    | inl w =>
      cases y with
      | inr y =>
        have eq : w = y.2 := e
        change Within E _ x _ y.2
        rw [← eq]
        exact Or.inl r
      | inl y => exact Or.inr ⟨fun h => a (congrArg Sum.inl h),w,r,e⟩

theorem leaf_girth (s : Simple E) (g : NoReturn E n) (d : ℕ) : NoReturn (LeafEdge d E) n := by
  rintro (z|z) x y a b w
  · cases x with
    | inr x => exact (leaf_fixed (congrArg Sum.inl (show z = x.2 from a)) w).symm
    | inl x =>
      cases y with
      | inr y =>
        exact leaf_fixed (congrArg Sum.inl (show z = y.2 from b)) (path_back (leaf_simple s d) w)
      | inl y =>
        have ne : x ≠ z := by intro h; subst x; exact s.1 z a
        exact congrArg Sum.inl (g z x y a b (parent_path ne w))
  exact (leaf_unique a).trans (leaf_unique b).symm

abbrev WordHost (d : ℕ) := LeafSpace d (WordVertex d)
def DirectHosts : ∀ Y : Type, (Y → Y → Prop) → Prop :=
  fun Y G => ∃ d, 3 ≤ d ∧ ∃ e : Y ≃ WordHost d,
    ∀ x y, G x y ↔ LeafEdge d WordEdge (e x) (e y)

theorem hosts_sparse : NowhereDense DirectHosts := by
  intro r
  let _ : ∀ d, Fintype (WordHost d) := fun d => Fintype.ofFinite _
  let size := fun d => Fintype.card (WordHost d)
  let bound := (range (6*r+3)).sup size + 3
  refine ⟨bound,?_⟩
  rintro Y G ⟨d,_,e,t⟩ h
  by_cases small : d < 6*r+3
  · obtain ⟨_,c,p,g,_⟩ := h
    have inj : Injective (e ∘ c) := fun i j eq => g _ _ _ (p i) ((e.injective eq).symm ▸ p j)
    have le : bound ≤ size d := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj
    have hi : size d ≤ (range (6*r+3)).sup size := le_sup (f := size) (mem_range.mpr small)
    unfold bound at le
    omega
  have s := leaf_simple (word_simple d) d
  have g := leaf_girth (word_simple d) (word_girth d) d
  have sym : Simple G := ⟨fun x a => s.1 _ ((t _ _).mp a),
    fun x y a => (t _ _).mpr (s.2 _ _ ((t _ _).mp a))⟩
  have tree : NoReturn G (6*r+3) := by
    intro z x y a b w
    apply e.injective
    apply g _ _ _ ((t _ _).mp a) ((t _ _).mp b)
    apply within_longer (r := 6*r+3) _ (by omega)
    suffices step : ∀ n y, Within G (· ≠ z) x n y →
        Within (LeafEdge d WordEdge) (· ≠ e z) (e x) n (e y) from step _ _ w
    intro n
    induction n with
    | zero => rintro _ ⟨p,rfl⟩; exact ⟨e.injective.ne p,rfl⟩
    | succ n ih =>
      rintro y (p|⟨a,v,p,q⟩)
      · exact Or.inl (ih _ p)
      exact Or.inr ⟨e.injective.ne a,_,ih _ p,(t _ _).mp q⟩
  exact no_triangle_minor sym tree (minor_smaller (by unfold bound; omega) h)

end SparseFO
