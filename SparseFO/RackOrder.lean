module
public import SparseFO.StaticPalette
public import SparseFO.GuardQuestion

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} {T X Y P V : Type} {n : ℕ}

noncomputable def slotMove : ∀ n, StepSymbol L T n → Fin n → Fin n
  | _,.cut _ J _ => numberedSlice _ J ∘ (cutIndex J).symm
  | _,.old | _,.color _ | _,.edge => id

theorem slot_move (r : StepSymbol L T n) (v : Fin n → Option Y) :
    childArguments numberedSlice n r v = v ∘ slotMove n r := by
  cases r <;> rfl

def numericStep (D : StructureOn L (Option X)) (H : Facts T Unit Empty Y) (x : X → Y) :
    StructureOn (StepSymbol L T) (Option Y) :=
  fun n r v => stepModel D H x n r (v ∘ slotMove n r)

noncomputable def restoreSlots : {P V : Type} → RealFO (StepSymbol L T) P V →
    RealFO (StepSymbol L T) P V
  | _,_,.eq i j => .eq i j
  | _,_,.atom r v => .atom r (v ∘ slotMove _ r)
  | _,_,.mark i j => .mark i j
  | _,_,.neg f => .neg (restoreSlots f)
  | _,_,.conj f g => .conj (restoreSlots f) (restoreSlots g)
  | _,_,@RealFO.allOf _ _ _ _ _ f => .allOf fun i => restoreSlots (f i)
  | _,_,@RealFO.ex _ _ _ _ _ f => .ex (restoreSlots f)
  | _,_,.subst g h f => .subst g h (restoreSlots f)

theorem restore_slots (D : StructureOn L (Option X)) (H : Facts T Unit Empty Y) (x : X → Y)
    (p : RealFO (StepSymbol L T) P V) (M : P → Finset (Option Y)) (v : V → Option Y) :
    RealSat (numericStep D H x) p M v ↔ RealSat (stepModel D H x) (restoreSlots p) M v := by
  induction p with
  | eq | mark | atom => rfl
  | neg _ ih => exact not_congr (ih M v)
  | conj _ _ ih jh => exact and_congr (ih M v) (jh M v)
  | allOf _ ih => exact forall_congr' fun i => ih i M v
  | ex _ ih => exact exists_congr fun a => ih M (Sum.elim a v)
  | subst g u _ ih => exact ih (M ∘ g) (v ∘ u)

theorem restore_old (q : GraphQuestion T n) :
    restoreSlots (oldTest (L := L) (P := P) q) = oldTest q := by
  induction q with
  | eq | unary | binary => rfl
  | bit e => exact e.elim
  | neg _ ih => simp only [oldTest,restoreSlots,ih]
  | ex _ ih => simp only [oldTest,restoreSlots,ih]; rfl
  | conj _ _ ih jh => simp only [oldTest,restoreSlots,ih,jh]

theorem restore_case (R : GraphReader L T) (r : L n) (J : Finset (Fin n)) :
    restoreSlots (placedCase (P := P) (numericLayout L) R r J) =
      placedCase (originalLayout L) R r J := by
  unfold placedCase
  split
  · simp only [restoreSlots,numericLayout,originalLayout,slotMove,numberedSlice,comp_def,
      Equiv.symm_apply_apply]
  exact restore_old _

theorem restore_mask (J : Finset (Fin n)) :
    restoreSlots (placedMask (L := L) (P := P) (T := T) J) = placedMask J := by
  unfold placedMask
  rw [restoreSlots]
  congr 1
  funext i
  split <;> rfl

theorem restore_placed (R : GraphReader L T) (p : RealFO L P V) :
    restoreSlots (placedFormula (numericLayout L) R p) = placedFormula (originalLayout L) R p := by
  induction p with
  | eq | mark => rfl
  | atom => simp only [placedFormula,placedAtom,restoreSlots,restore_mask,restore_case]
  | neg _ ih | subst _ _ _ ih => simp only [placedFormula,restoreSlots,ih]
  | conj _ _ ih jh => simp only [placedFormula,restoreSlots,ih,jh]
  | allOf _ ih => simp only [placedFormula,restoreSlots,ih]
  | ex _ ih => simp only [placedFormula,restoreSlots,stepDomain,restore_old,ih]; rfl

end SparseFO
