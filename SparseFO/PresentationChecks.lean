module
public import SparseFO.BookCharts

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} {I A J V K X : Type} [DecidableEq I] [Finite A]
    {P : SortBook L I A} {D : StructureOn L X} {k t : ℕ}

def Feeds (p : QExpr P (J ⊕ Unit)) (D : StructureOn L X) (a : J → QNode P D)
    (x : QNode P D) := p.run D (Sum.elim a (Point x))

variable [Finite I]

def QSupply [Finite J] (p : QExpr P (J ⊕ Unit)) (i : I) (src : J → I) : Bare L Empty :=
  QFor (QIf (QTag () i) (QSome (QAnd (QAll fun j => QTag (.inl j) (src j)) p)))

def Supplied (p : QExpr P (J ⊕ Unit)) (i : I) (src : J → I) (D : StructureOn L X) :=
  ∀ x : QNode P D, x.1 = i → ∃ a, (∀ j, (a j : QNode P D).1 = src j) ∧ Feeds p D a x

theorem q_supply [Finite J] (p : QExpr P (J ⊕ Unit)) (i : I) (src : J → I)
    (D : StructureOn L X) :
    Interp D (QSupply p i src) Empty.elim ↔ Supplied p i src D := by
  rw [QSupply,q_for]
  constructor
  · exact fun h x => h (Point x)
  intro h v
  have eq : v = Point (v ()) := by funext u; cases u; rfl
  rw [eq]
  exact h (v ())

def QDetermines [Finite V] [Finite K] (p : QExpr P V) (f : K → V) (j : V) : Bare L Empty :=
  QFor (QIf (QAnd (QRename p Sum.inl) (QRename p Sum.inr))
    (QIf (QAll fun k => QEqual (.inl (f k)) (.inr (f k))) (QEqual (.inl j) (.inr j))))

def DeterminesAt (p : QExpr P V) (f : K → V) (j : V) (D : StructureOn L X) :=
  ∀ a b, p.run D a → p.run D b → (∀ k, a (f k) = b (f k)) → a j = b j

theorem q_determines [Finite V] [Finite K] (p : QExpr P V) (f : K → V) (j : V)
    (D : StructureOn L X) :
    Interp D (QDetermines p f j) Empty.elim ↔ DeterminesAt p f j D := by
  rw [QDetermines,q_for]
  exact ⟨fun h a b ha hb => h (Sum.elim a b) ⟨ha,hb⟩,
    fun h v e => h (v ∘ Sum.inl) (v ∘ Sum.inr) e.1 e.2⟩

def QRecover (p : QExpr P (Fin k ⊕ Unit)) (t : ℕ) : Bare L Empty :=
  .allOf fun s : {s : Finset (Fin k) // s.card = t} =>
    QDetermines p (fun j : ↥s.val => .inl j.val) (.inr ())

theorem q_recover (p : QExpr P (Fin k ⊕ Unit)) (D : StructureOn L X) (t : ℕ) :
    Interp D (QRecover p t) Empty.elim ↔ Recovered t (Feeds p D) := by
  change (∀ s : {s : Finset (Fin k) // s.card = t}, Interp D
    (QDetermines p (fun j : ↥s.val => .inl j.val) (.inr ())) Empty.elim) ↔ _
  simp only [q_determines]
  constructor
  · exact fun h s sz a b u v x y e => h ⟨s,sz⟩ (Sum.elim a (Point u))
      (Sum.elim b (Point v)) x y (fun j => e _ j.property)
  intro h s a b u v e
  have eq (w : Fin k ⊕ Unit → QNode P D) :
      Sum.elim (w ∘ Sum.inl) (Point (w (.inr ()))) = w := by
    funext i; rcases i with _|⟨⟩ <;> rfl
  apply h s.val s.property (a ∘ Sum.inl) (b ∘ Sum.inl)
  · unfold Feeds; rwa [eq]
  · unfold Feeds; rwa [eq]
  exact fun i hi => e ⟨i,hi⟩

def QPairDomain (p : QExpr P (TwoRoles ⊕ Unit)) : QExpr P TwoRoles :=
  QSome (QRename p Sum.swap)

theorem q_pair_domain (p : QExpr P (TwoRoles ⊕ Unit)) (D : StructureOn L X)
    (x y : QNode P D) :
    QBinary (QPairDomain p) D x y ↔ ∃ z, Feeds p D (AtTwo x y) z := by
  have e (v : Unit → QNode P D) : Sum.elim v (AtTwo x y) ∘ Sum.swap =
      Sum.elim (AtTwo x y) (Point (v ())) := by
    funext i; rcases i with _|⟨⟩ <;> rfl
  change (∃ v, p.run D (Sum.elim v (AtTwo x y) ∘ Sum.swap)) ↔ _
  simp only [e]
  exact ⟨fun ⟨v,h⟩ => ⟨_,h⟩,fun ⟨z,h⟩ => ⟨Point z,h⟩⟩

def PairTests (p : QExpr P (TwoRoles ⊕ Unit)) (i l r : I) (s : ℕ) : Bare L Empty :=
  .conj (QSupply p i (AtTwo l r)) (.conj (QDetermines p Sum.inl (.inr ()))
    (.conj (.allOf fun j => QDetermines p Sum.inr (.inl j)) (QBan (QPairDomain p) s)))

def PairLaws (p : QExpr P (TwoRoles ⊕ Unit)) (i l r : I) (s : ℕ) (D : StructureOn L X) :=
  Supplied p i (AtTwo l r) D ∧ DeterminesAt p Sum.inl (.inr ()) D ∧
  (∀ j, DeterminesAt p Sum.inr (.inl j) D) ∧ ¬ RectangleOf (QBinary (QPairDomain p) D) s

theorem pair_tests (p : QExpr P (TwoRoles ⊕ Unit)) (i l r : I) (s : ℕ)
    (D : StructureOn L X) :
    Interp D (PairTests p i l r s) Empty.elim ↔ PairLaws p i l r s D :=
  and_congr (q_supply p i _ D) (and_congr (q_determines p _ _ D)
    (and_congr (forall_congr' fun j => q_determines p _ (.inl j) D) (q_ban _ D s)))

def ListTests (p : QExpr P (Fin k ⊕ Unit)) (i l : I) (t : ℕ) : Bare L Empty :=
  .conj (QSupply p i (fun _ => l)) (QRecover p t)

theorem list_tests (p : QExpr P (Fin k ⊕ Unit)) (i l : I) (t : ℕ) (D : StructureOn L X) :
    Interp D (ListTests p i l t) Empty.elim ↔
    Supplied p i (fun _ => l) D ∧ Recovered t (Feeds p D) :=
  and_congr (q_supply p i _ D) (q_recover p D t)

end SparseFO
