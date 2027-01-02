module
public import SparseFO.TagTransfer

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J : Type} {n m : ℕ}
    {D : PoolData L X}

/-- A sort specified on tuples of real elements. Equality is used only on
the domain. All the tests in a construction are common to the family. -/
structure Presented (X : Ω → Type) where
  slot : Type
  [small : Finite slot]
  live : ∀ o, (slot → X o) → Prop
  same : ∀ o, (slot → X o) → (slot → X o) → Prop

attribute [instance] Presented.small

def RealPresentation (X : Ω → Type) : Presented X where
  slot := Unit
  live := fun _ _ => True
  same := fun _ a b => a () = b ()

variable (u : I → Presented X)
abbrev Places := Σ i, (u i).slot
abbrev Picks (o : Ω) := Places u → X o
def PickAt {o : Ω} (a : Picks u o) (i : I) : (u i).slot → X o := fun j => a ⟨i,j⟩

def WellSorted (o : Ω) (a : Picks u o) := ∀ i, (u i).live o (PickAt u a i)
def SamePicks (o : Ω) (a b : Picks u o) := ∀ i, (u i).same o (PickAt u a i) (PickAt u b i)

variable [Finite I] (A : ∀ o, StructureOn L (X o)) (d : Bare L (Places u))

def BuiltSort (r : ∀ o, Picks u o → Picks u o → Prop) : Presented X where
  slot := Places u
  live o := Interp (A o) d
  same o a b := Interp (A o) d a ∧ Interp (A o) d b ∧ r o a b

structure SaturatedRoles : Prop where
  typed : ∀ o a, Interp (A o) d a → WellSorted u o a
  change : ∀ o a b, Interp (A o) d a → WellSorted u o b → SamePicks u o a b → Interp (A o) d b

def EqualBy (r : Bare L (Places u ⊕ Places u)) (o : Ω) (a b : Picks u o) :=
  Interp (A o) r (Sum.elim a b)

structure QuotientLaw (r : Bare L (Places u ⊕ Places u)) : Prop extends SaturatedRoles u A d where
  equiv : ∀ o, Equivalence (fun a b : {v // Interp (A o) d v} => EqualBy u A r o a.val b.val)
  respects : ∀ o a b, Interp (A o) d a → Interp (A o) d b → SamePicks u o a b → EqualBy u A r o a b

def NoGrid (w : TwoRoles → Presented X) (p : Bare L (Places w)) (s : ℕ) :=
  ∀ o, ¬ ∃ a : Fin s → Fin s → Picks w o, (∀ i j, Interp (A o) p (a i j)) ∧
    ∀ i j k l, ((w (.inl ())).same o (PickAt w (a i j) (.inl ())) (PickAt w (a k l) (.inl ())) ↔
      i = k) ∧ ((w (.inr ())).same o (PickAt w (a i j) (.inr ())) (PickAt w (a k l) (.inr ())) ↔
      j = l)

/-- Real-parameter presentations. Unary images, restrictions and copies
are the list constructor with one position and threshold one. -/
inductive AdmissibleSort (A : ∀ o, StructureOn L (X o)) : Presented X → Prop where
  | real : AdmissibleSort A (RealPresentation X)
  | list {k t : ℕ} (v : Presented X) (d : Bare L (Places (fun _ : Fin k => v)))
      (r : Bare L (Places (fun _ : Fin k => v) ⊕ Places (fun _ : Fin k => v))) :
      AdmissibleSort A v → 0 < t → 2*t ≤ k+1 → QuotientLaw (fun _ : Fin k => v) A d r →
      (∀ o (s : Finset (Fin k)), s.card = t → ∀ a b, Interp (A o) d a → Interp (A o) d b →
        (∀ i ∈ s, v.same o (PickAt (fun _ => v) a i) (PickAt (fun _ => v) b i)) →
        Interp (A o) r (Sum.elim a b)) →
      AdmissibleSort A (BuiltSort (fun _ : Fin k => v) A d (EqualBy (fun _ => v) A r))
  | pair (w : TwoRoles → Presented X) (p : Bare L (Places w)) :
      (∀ i, AdmissibleSort A (w i)) → SaturatedRoles w A p → (∃ s, NoGrid A w p s) →
      AdmissibleSort A (BuiltSort w A p (SamePicks w))

def Describes {p} (c : TagCode D p) : Presented X where
  slot := c.slot
  live o a := ∃ x, ReadsTag c o a x
  same o a b := ∃ x, ReadsTag c o a x ∧ ReadsTag c o b x

def Carried (D : PoolData L X) (v : Presented X) :=
  ∃ p, PoolTags D p ∧ ∃ c : TagCode D p, Describes c = v

end
end SparseFO
