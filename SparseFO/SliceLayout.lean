module
public import SparseFO.RelayJobs

@[expose] public section
open Function Finset
namespace SparseFO


variable {L : ℕ → Type} {T P V : Type} {n : ℕ}

/-- Each relation has a finite list of masks. The table fixes the
coordinate convention shared with the producer of each slice. -/
abbrev SliceLayout (L : ℕ → Type) :=
  ∀ k, L k → ∀ J : Finset (Fin k), OldPosition J ≃ Fin (Fintype.card (OldPosition J))

def numericLayout (L : ℕ → Type) : SliceLayout L := fun _ _ _ => Encodable.fintypeEquivFin

def placedMask (J : Finset (Fin n)) : RealFO (StepSymbol L T) P (Fin n) :=
  .allOf fun i => if i ∈ J then .neg (wasOld i) else wasOld i

def maskWire (J : Finset (Fin n)) : Wiring (placedMask (L := L) (T := T) (P := P) J) :=
  .allOf fun _ => by split; exact .neg .atom; exact .atom

variable (z : SliceLayout L) (R : GraphReader L T)

def placedCase (r : L n) (J : Finset (Fin n)) : RealFO (StepSymbol L T) P (Fin n) :=
  if h : J.Nonempty then .atom (.cut r J h) (fun i => ((z n r J).symm i).val)
  else oldTest (R.read n r)

def placedAtom (r : L n) : RealFO (StepSymbol L T) P (Fin n) :=
  .allOf fun J => .neg (.conj (placedMask J) (.neg (placedCase z R r J)))

def placedFormula : {P V : Type} → RealFO L P V → RealFO (StepSymbol L T) P V
  | _,_,.eq i j => .eq i j
  | _,_,.mark i j => .mark i j
  | _,_,.atom r v => .subst id v (placedAtom z R r)
  | _,_,.neg f => .neg (placedFormula f)
  | _,_,.conj f g => .conj (placedFormula f) (placedFormula g)
  | _,_,@RealFO.allOf _ _ _ _ _ f => .allOf fun i => placedFormula (f i)
  | _,_,@RealFO.ex _ _ _ I _ f =>
    .ex (.conj (.allOf fun i : I => stepDomain R (.inl i)) (placedFormula f))
  | _,_,.subst g h f => .subst g h (placedFormula f)

def placedWire : {P V : Type} → {p : RealFO L P V} → Wiring p → Wiring (placedFormula z R p)
  | _,_,_,.eq => .eq
  | _,_,_,.mark => .mark
  | _,_,_,@Wiring.atom _ _ _ _ _ _ =>
    .subst (.allOf fun J => .neg (.conj (maskWire J) (.neg (by
      unfold placedCase
      split
      · exact .atom
      exact wireOld _))))
  | _,_,_,.neg p => .neg (placedWire p)
  | _,_,_,.conj p q => .conj (placedWire p) (placedWire q)
  | _,_,_,@Wiring.allOf _ _ _ I _ _ _ f => .allOf (J := I) fun i => placedWire (f i)
  | _,_,_,@Wiring.ex _ _ _ I _ _ _ p => .ex (J := I) (.conj (.allOf fun _ => .neg (.conj .atom
      (.neg (.subst (wireOld R.domain))))) (placedWire p))
  | _,_,_,.subst p => .subst (placedWire p)

noncomputable def originalLayout (L : ℕ → Type) : SliceLayout L := fun _ _ J => cutIndex J

theorem placed_eq (p : RealFO L P V) : placedFormula (originalLayout L) R p = stepFormula R p := by
  induction p with
  | eq | mark => rfl
  | @atom P _ _ _ _ =>
    have eq {n} (J : Finset (Fin n)) : placedMask (L := L) (T := T) (P := P) J = maskTest J := by
      unfold placedMask maskTest Toggle
      congr 1
      funext i
      by_cases h : i ∈ J <;> simp [h]
    simp only [placedFormula,stepFormula,placedAtom,eq]
    rfl
  | neg _ ih | ex _ ih | subst _ _ _ ih => simp only [placedFormula,stepFormula,ih]
  | conj _ _ ih jh => simp only [placedFormula,stepFormula,ih,jh]
  | allOf _ ih => simp only [placedFormula,stepFormula,ih]

end SparseFO
