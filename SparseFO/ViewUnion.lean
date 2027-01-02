module
public import SparseFO.VisibleGuards

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO

variable {L T V : ℕ → Type} {X Y I J P : Type}
    {A : Expansion L T} {B : Expansion V T} {f : A.space → B.space}

/-- A summand keeps its domain and its own predicates on that domain.
Outside the domain no preservation of atoms is required. -/
structure SameView (A : Expansion L T) (B : Expansion V T) (f : A.space → B.space) : Prop where
  inj : Set.InjOn f (PublicSet A)
  image : f '' PublicSet A = PublicSet B
  atom : ∀ n r v, InBase (PublicSet A) v →
    (Interp A.full (A.view.rel n r) v ↔ Interp B.full (B.view.rel n r) (f ∘ v))

theorem view_union (h : SameView A B f) (p : RealFO T P I)
    (m : P → Finset A.space) (n : P → Finset B.space)
    (marks : ∀ j x, x ∈ PublicSet A → (x ∈ m j ↔ f x ∈ n j))
    (v : I → A.space) (inside : InBase (PublicSet A) v) :
    RealSat A.full (Relative A.view p) m v ↔ RealSat B.full (Relative B.view p) n (f ∘ v) := by
  induction p with
  | eq i j => exact ⟨congrArg f,fun e => h.inj (inside i) (inside j) e⟩
  | mark j i => exact marks _ _ (inside i)
  | atom r g =>
    have l : m ∘ (Empty.elim : Empty → _) = Empty.elim := funext fun i => i.elim
    have t : n ∘ (Empty.elim : Empty → _) = Empty.elim := funext fun i => i.elim
    simp only [Relative,RealSat,l,t]
    exact h.atom _ r (v ∘ g) (fun i => inside _)
  | neg _ ih => exact not_congr (ih _ _ marks _ inside)
  | conj _ _ ih jh => exact and_congr (ih _ _ marks _ inside) (jh _ _ marks _ inside)
  | allOf _ ih => exact forall_congr' fun i => ih i _ _ marks _ inside
  | subst t g _ ih => exact ih _ _ (fun j => marks (t j)) _ (fun i => inside (g i))
  | @ex P I J _ p ih =>
    have l : m ∘ (Empty.elim : Empty → _) = Empty.elim := funext fun i => i.elim
    have t : n ∘ (Empty.elim : Empty → _) = Empty.elim := funext fun i => i.elim
    simp only [Relative,RealSat,l,t]
    have step (u : J → A.space) (hu : InBase (PublicSet A) u) := ih m n marks (Sum.elim u v)
      (by rintro (i|i); exact hu i; exact inside i)
    have eq (u : J → A.space) : f ∘ Sum.elim u v = Sum.elim (f ∘ u) (f ∘ v) :=
      by funext i; cases i <;> rfl
    constructor
    · rintro ⟨u,hu,e⟩
      refine ⟨f ∘ u,?_,?_⟩
      · intro i
        change f (u i) ∈ PublicSet B
        rw [← h.image]
        exact ⟨_,hu i,rfl⟩
      rw [← eq]
      exact (step u hu).mp e
    rintro ⟨w,hw,e⟩
    have sub (i) : w i ∈ f '' PublicSet A := by rw [h.image]; exact hw i
    choose u hu he using sub
    have ev := step u hu
    rw [eq,show f ∘ u = w from funext he] at ev
    exact ⟨u,hu,ev.mpr e⟩

theorem same_visible (h : SameView A B f) (p : Bare T I)
    (v : I → A.space) (inside : InBase (PublicSet A) v) :
    Expressed A p v ↔ Expressed B p (f ∘ v) :=
  view_union h p Empty.elim Empty.elim (fun i => i.elim) v inside

theorem empty_visible (A : Expansion L T) (empty : PublicSet A = ∅)
    [Finite J] [Nonempty J] (p : Bare T (J ⊕ I)) (v : I → A.space) :
    ¬ Expressed A (.ex p) v ∧ Expressed A (.neg (.ex (.neg p))) v := by
  have no (q : Bare T (J ⊕ I)) : ¬ Expressed A (.ex q) v := by
    rw [visible_ex,empty]
    exact fun ⟨_,t,_⟩ => t Classical.ofNonempty
  exact ⟨no p,no (.neg p)⟩

end SparseFO
