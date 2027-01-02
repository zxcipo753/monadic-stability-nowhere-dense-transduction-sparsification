module
public import SparseFO.PoolTheory

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I W : Type}
    {D : ∀ o, StructureOn L (X o)} {E : StructureOn L W} {k : ℕ}

def ImageTag [Finite I] (g : Bare L (I ⊕ Unit)) : Bare L Unit := .ex g

theorem image_tag [Finite I] (E : StructureOn L W) (g : Bare L (I ⊕ Unit)) (x : W) :
    InsideTag E (ImageTag g) x ↔ ∃ a, RuleGraph E g a x := Iff.rfl

def ExactPair (L : ℕ → Type) : Bare L (TwoRoles ⊕ TwoRoles) :=
  .allOf fun i => .eq (.inl i) (.inr i)

theorem exact_pair (E : StructureOn L W) (a b) :
    Interp E (ExactPair L) (Sum.elim a b) ↔ a = b := funext_iff.symm

def ProjectSlot (g : Bare L (TwoRoles ⊕ Unit)) (i : TwoRoles) : Bare L TwoRoles :=
  .ex (I := TwoRoles) (.conj (.eq (.inl i) (.inr (.inr ())))
    (.subst id (Sum.elim Sum.inl (fun _ => .inr (.inl ()))) g))

theorem project_slot (E : StructureOn L W) (g : Bare L (TwoRoles ⊕ Unit)) (i : TwoRoles)
    (z x : W) :
    Interp E (ProjectSlot g i) (AtTwo z x) ↔ ∃ v, v i = x ∧ RuleGraph E g v z := by
  have t (v : TwoRoles → W) :
      Sum.elim v (AtTwo z x) ∘ Sum.elim Sum.inl (fun _ : Unit => .inr (.inl ())) =
      Sum.elim v (Point z) := by funext j; cases j <;> rfl
  simp only [ProjectSlot,Interp,RealSat,t,comp_id,RuleGraph]
  rfl

theorem pair_slots {p : Bare L TwoRoles} {g : Bare L (TwoRoles ⊕ Unit)}
    (h : ImageLaw E p (ExactPair L) g) :
    PairImage E (ProjectSlot g (.inl ())) (ProjectSlot g (.inr ())) (ImageTag g) p := by
  have one (z : W) (a b) (u : RuleGraph E g a z) (v : RuleGraph E g b z) : a = b :=
    (exact_pair E a b).mp ((h.2.2 _ _ _ _ u v).mp rfl)
  have proj (i z x y) (u : Interp E (ProjectSlot g i) (AtTwo z x))
      (v : Interp E (ProjectSlot g i) (AtTwo z y)) : x = y := by
    obtain ⟨a,rfl,t⟩ := (project_slot _ _ _ _ _).mp u
    obtain ⟨b,rfl,w⟩ := (project_slot _ _ _ _ _).mp v
    rw [one z a b t w]
  have both (z x y) : Interp E (ProjectSlot g (.inl ())) (AtTwo z x) ∧
      Interp E (ProjectSlot g (.inr ())) (AtTwo z y) ↔ RuleGraph E g (AtTwo x y) z := by
    rw [project_slot,project_slot]
    constructor
    · rintro ⟨⟨a,rfl,u⟩,⟨b,rfl,v⟩⟩
      rw [one z b a v u,show AtTwo (a (.inl ())) (a (.inr ())) = a by funext j; cases j <;> rfl]
      exact u
    exact fun t => ⟨⟨_,rfl,t⟩,⟨_,rfl,t⟩⟩
  refine ⟨proj _,proj _,fun z x y u v => ⟨⟨_,(both z x y).mp ⟨u,v⟩⟩,
    h.1 _ _ ((both z x y).mp ⟨u,v⟩)⟩,?_,?_⟩
  · intro x y t
    obtain ⟨z,u⟩ := h.2.1 _ t
    exact ⟨z,(both _ _ _).mpr u,fun w v => (h.2.2 _ _ _ _ ((both _ _ _).mp v) u).mpr
      ((exact_pair _ _ _).mpr rfl)⟩
  rintro z ⟨a,t⟩
  exact ⟨a (.inl ()),a (.inr ()),(both _ _ _).mpr (by
    rwa [show AtTwo (a (.inl ())) (a (.inr ())) = a by funext j; cases j <;> rfl])⟩

theorem list_slots (h : PoolTheory D W E) {p : Bare L (Fin k)} {r : Bare L (Fin k ⊕ Fin k)}
    {g : Bare L (Fin k ⊕ Unit)} {u : Bare L Unit}
    (ok : ∀ o, ImageLaw (D o) p r g)
    (fresh : ∀ o x, InsideTag (D o) u x → ¬ InsideTag (D o) (ImageTag g) x) :
    ListImage E u (ImageTag g) g (Interp E p) (fun a b => Interp E r (Sum.elim a b)) := by
  have t := theory_image h ok
  exact ⟨fun x a b => pool_every h (.neg (.conj u (ImageTag g))) (fun o v r => fresh o (v ())
    (by simpa only [InsideTag,Interp,show Point (v ()) = v by funext i; cases i; rfl] using r.1)
    (by simpa only [InsideTag,Interp,show Point (v ()) = v by funext i; cases i; rfl] using r.2))
    (Point x) ⟨a,b⟩, fun a x m => ⟨t.1 a x m,⟨a,m⟩⟩,fun _ v => v,t.2.1,t.2.2⟩

/-- A derivation expressed in the full language. At each constructor
the old tags, domain and kernel are uniform on the entire class. -/
inductive LegalTag (K : Structures L) (u : Bare L Unit) : Bare L Unit → Prop where
  | base : LegalTag K u u
  | lists {k t : ℕ} (l : Bare L Unit) (p : Bare L (Fin k)) (r : Bare L (Fin k ⊕ Fin k))
      (g : Bare L (Fin k ⊕ Unit)) :
      LegalTag K u l → 0 < t → 2*t ≤ k+1 →
      (∀ W E, K W E → ∀ a, Interp E p a → ∀ i, InsideTag E l (a i)) →
      (∀ W E, K W E → ∀ s : Finset (Fin k), s.card = t → ∀ a b, Interp E p a →
        Interp E p b → (∀ i ∈ s, a i = b i) → Interp E r (Sum.elim a b)) →
      (∀ W E, K W E → ImageLaw E p r g) → LegalTag K u (ImageTag g)
  | pairs (l r : Bare L Unit) (b : Bare L TwoRoles) (g : Bare L (TwoRoles ⊕ Unit)) :
      LegalTag K u l → LegalTag K u r → SmallLink K b →
      (∀ W E, K W E → ∀ x y, Interp E b (AtTwo x y) → InsideTag E l x ∧ InsideTag E r y) →
      (∀ W E, K W E → ImageLaw E b (ExactPair L) g) → LegalTag K u (ImageTag g)

end
end SparseFO
