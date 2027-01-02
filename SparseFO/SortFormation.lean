module
public import SparseFO.PanelReuse

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} {K : Structures L} {A : Bare L Unit → Prop} {X I J : Type}
  {D : StructureOn L X} {R T : Signal L I}

variable {k t : ℕ}

structure ListImage (D : StructureOn L X) (p q : Bare L Unit) (g : Bare L (Fin k ⊕ Unit))
    (dom : (Fin k → X) → Prop) (same : (Fin k → X) → (Fin k → X) → Prop) : Prop where
  fresh : ∀ x, InsideTag D p x → ¬ InsideTag D q x
  typed : ∀ a x, RuleGraph D g a x → dom a ∧ InsideTag D q x
  onto : ∀ x, InsideTag D q x → ∃ a, RuleGraph D g a x
  total : ∀ a, dom a → ∃ x, RuleGraph D g a x
  kernel : ∀ a b x y, RuleGraph D g a x → RuleGraph D g b y → (x = y ↔ same a b)

structure PairImage (D : StructureOn L X) (p q : Bare L TwoRoles) (u : Bare L Unit)
    (b : Bare L TwoRoles) : Prop where
  left : ∀ z x y, Interp D p (AtTwo z x) → Interp D p (AtTwo z y) → x = y
  right : ∀ z x y, Interp D q (AtTwo z x) → Interp D q (AtTwo z y) → x = y
  typed : ∀ z x y, Interp D p (AtTwo z x) → Interp D q (AtTwo z y) →
    InsideTag D u z ∧ Interp D b (AtTwo x y)
  total : ∀ x y, Interp D b (AtTwo x y) →
    ∃! z, Interp D p (AtTwo z x) ∧ Interp D q (AtTwo z y)
  onto : ∀ z, InsideTag D u z → ∃ x y, Interp D p (AtTwo z x) ∧ Interp D q (AtTwo z y)

/-- Availability of the two elementary sort operations in a common
full vocabulary. This interface makes no assertion about readers. -/
structure SortFormation (K : Structures L) (A : Bare L Unit → Prop) : Prop where
  list : ∀ {k t : ℕ} (p : Bare L Unit) (dom : Bare L (Fin k)) (ker : Bare L (Fin k ⊕ Fin k)),
    A p → 0 < t → 2*t ≤ k+1 →
    (∀ X D, K X D → ∀ a, Interp D dom a → ∀ j, InsideTag D p (a j)) →
    (∀ X D, K X D → Equivalence (fun a b => Interp D ker (Sum.elim a b))) →
    (∀ X D, K X D → ∀ s : Finset (Fin k), s.card = t → ∀ a b, Interp D dom a →
      Interp D dom b → (∀ i ∈ s, a i = b i) → Interp D ker (Sum.elim a b)) →
    ∃ q g, A q ∧ ∀ X D, K X D → ListImage D p q g (Interp D dom)
      (fun a b => Interp D ker (Sum.elim a b))
  pair : ∀ (l r : Bare L Unit) (b : Bare L TwoRoles), A l → A r → SmallLink K b →
    (∀ X D, K X D → ∀ x y, Interp D b (AtTwo x y) → InsideTag D l x ∧ InsideTag D r y) →
    ∃ u p q, A u ∧ ∀ X D, K X D → PairImage D p q u b

theorem image_of_lists (h : SortFormation K A) {p : Bare L Unit} (a : A p)
    (pos : 0 < t) (sz : 2*t ≤ k+1) (dom : Signal L (Fin k))
    {Y : Type → Type} (f : ∀ X, StructureOn L X → (Fin k → X) → Y X)
    (domain : ∃ d : Bare L (Fin k), ∀ X (D : StructureOn L X) v, Interp D d v ↔ dom X D v)
    (kernel : ∃ e : Bare L (Fin k ⊕ Fin k), ∀ X (D : StructureOn L X) v w,
      Interp D e (Sum.elim v w) ↔ f X D v = f X D w)
    (typed : ∀ X D v, dom X D v → ∀ j, InsideTag D p (v j))
    (recover : ∀ X D, ∀ s : Finset (Fin k), s.card = t → ∀ v w, dom X D v →
      dom X D w → (∀ i ∈ s, v i = w i) → f X D v = f X D w) :
    ∃ q g, A q ∧ ∀ X D, K X D → ListImage D p q g (dom X D) (fun v w => f X D v = f X D w) := by
  obtain ⟨d,hd⟩ := domain
  obtain ⟨e,he⟩ := kernel
  have eq (X) (D : StructureOn L X) :
      (fun v w => Interp D e (Sum.elim v w)) = (fun v w => f X D v = f X D w) :=
    funext fun v => funext fun w => propext (he _ _ v w)
  have good (X) (D : StructureOn L X) : Interp D d = dom X D :=
    funext fun v => propext (hd _ _ v)
  obtain ⟨q,g,u,r⟩ := h.list (t := t) p d e a pos sz
    (fun _ _ _ v m => typed _ _ v ((hd _ _ _).mp m))
    (fun X D _ => by rw [eq]; exact ⟨fun _ => rfl,Eq.symm,Eq.trans⟩)
    (fun X D _ s hs v w hv hw j => (he _ _ _ _).mpr
      (recover X D s hs v w ((hd _ _ _).mp hv) ((hd _ _ _).mp hw) j))
  exact ⟨q,g,u,fun X D m => by simpa only [good,eq] using r _ _ m⟩

theorem link_of_function {b : Bare L TwoRoles}
    (single : ∀ X D, K X D → ∀ z x y, Interp D b (AtTwo z x) → Interp D b (AtTwo z y) → x = y) :
    SmallLink K b := by
  refine ⟨2,?_⟩
  rintro X D m ⟨a,c,_,inj,t⟩
  exact (show (0 : Fin 2) ≠ 1 by decide) (inj (single X D m _ _ _ (t 0 0) (t 0 1)))

end
end SparseFO

