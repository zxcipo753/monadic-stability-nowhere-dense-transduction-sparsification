module
public import SparseFO.ZPrefixSlices
public import SparseFO.HostTranslation

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

/-- Vocabulary of one prefix extension. "Old" includes the marker
and the auxiliary vertices. The unique point outside it is the new real. -/
inductive StepSymbol (L : ℕ → Type) (T : Type) : ℕ → Type where
  | old : StepSymbol L T 1
  | color : T → StepSymbol L T 1
  | edge : StepSymbol L T 2
  | cut {n : ℕ} (r : L n) (J : Finset (Fin n)) (_ : J.Nonempty) :
      StepSymbol L T (Fintype.card (OldPosition J))

variable {L : ℕ → Type} {T X Y : Type} {n a : ℕ}

theorem step_arity (b : 3 ≤ a) (bound : ∀ k, L k → k ≤ a) (s : StepSymbol L T n) :
    n < a := by
  cases s with
  | old | color | edge => omega
  | @cut k r J h =>
    obtain ⟨j,t⟩ := h
    have lt := Fintype.card_lt_of_injective_not_surjective
      (Subtype.val : OldPosition J → Fin k) Subtype.val_injective (fun sur => by
        obtain ⟨i,e⟩ := sur j; exact i.property (e.symm ▸ t))
    rw [Fintype.card_fin] at lt
    exact lt.trans_le (bound k r)

theorem step_finite [Finite (Σ n, L n)] [Finite T] :
    Finite (Σ n, StepSymbol L T n) := by
  let I := Σ s : Σ k, L k, {J : Finset (Fin s.1) // J.Nonempty}
  let f : Bool ⊕ T ⊕ I → Σ n, StepSymbol L T n := Sum.elim
    (fun b => if b then ⟨_,.old⟩ else ⟨_,.edge⟩)
    (Sum.elim (fun t => ⟨_,.color t⟩) (fun u => ⟨_,.cut u.1.2 u.2.val u.2.property⟩))
  refine Finite.of_surjective f ?_
  rintro ⟨m,r⟩
  cases r with
  | old => exact ⟨.inl true,rfl⟩
  | edge => exact ⟨.inl false,rfl⟩
  | color t => exact ⟨.inr (.inl t),rfl⟩
  | cut r J h => exact ⟨.inr (.inr ⟨⟨_,r⟩,J,h⟩),rfl⟩

abbrev cutIndex (J : Finset (Fin n)) := Fintype.equivFin (OldPosition J)

def stepModel (D : StructureOn L (Option X)) (G : Facts T Unit Empty Y) (p : X → Y) :
    StructureOn (StepSymbol L T) (Option Y)
  | _,.old,v => (v 0).isSome
  | _,.color t,v => ∃ y, v 0 = some y ∧ G.unary t y
  | _,.edge,v => ∃ y z, v 0 = some y ∧ v 1 = some z ∧ G.binary () y z
  | _,.cut r J _,v => ∃ w, (∀ i, v (cutIndex J i) = some (p (w i))) ∧ D _ r (spliceTuple J w)

theorem step_cut (D : StructureOn L (Option X)) (G : Facts T Unit Empty Y) (p : X → Y)
    (r : L n) (J : Finset (Fin n)) (h : J.Nonempty) (a : OldPosition J → Y) :
    stepModel D G p _ (.cut r J h) (some ∘ a ∘ (cutIndex J).symm) ↔
      insertSlice D p r J a := by
  simp only [stepModel,Function.comp_apply,Equiv.symm_apply_apply,Option.some.injEq,insertSlice,
    funext_iff]
  exact exists_congr fun w => and_congr_left' (forall_congr' fun i => eq_comm)

end
end SparseFO
