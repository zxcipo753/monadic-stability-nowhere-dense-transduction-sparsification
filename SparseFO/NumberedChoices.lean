module
public import SparseFO.BinderTables
public import SparseFO.LowerColumns

@[expose] public section
open Function Finset
namespace SparseFO
variable {n k Q : ℕ} {P J : Type} [Fintype J] [DecidableEq J] (e : BinderOrder J)

def choiceCell (t : J → SourcePin n P) (tab : (J → Bool) → Bool) :=
  bindTable e (fun j => CellMux.mux (t j)) (fun b => .wire (.fixed (tab b)))

theorem choice_cell (v : OpenRows P) (t : J → SourcePin n P) (tab : (J → Bool) → Bool) :
    evalCell v (linkCell (choiceCell e t tab)) = tab (fun j => portRead v (portLink (t j))) := by
  have h (j : J) (p q : CellMux P (PinCode n)) :
      evalCell v (linkCell (.mux (t j) p q)) = if portRead v (portLink (t j))
        then evalCell v (linkCell p) else evalCell v (linkCell q) := by
    rw [linkCell,evalCell]
    cases portRead v (portLink (t j)) <;> rfl
  exact bind_read e (fun j => CellMux.mux (t j)) (fun b => .wire (.fixed (tab b)))
    (fun a => evalCell v (linkCell a)) _ h

theorem choice_mass (t : J → SourcePin n P) (tab : (J → Bool) → Bool) :
    cellMass (choiceCell e t tab) = 2*Fintype.card (J → Bool) := by
  rw [choiceCell,bind_sum _ _ _ cellMass (fun _ _ _ => rfl)]
  simp [cellMass,mul_comm]

def numberedCombine (x₀ : Fin n) (S : Finset (Fin n)) (src : J → Assembly n P)
    (tab : (J → Bool) → Bool) : Assembly n P :=
  namedBank e src (putSlots x₀ S (fun x => choiceCell e (fun j => namedTap e j S x) tab))

theorem numbered_combine (v : OpenRows P) (x₀ : Fin n) (S : Finset (Fin n))
    (src : J → Assembly n P) (tab : (J → Bool) → Bool) :
    onPanel v (numberedCombine e x₀ S src tab) =
      rowOf x₀ S (fun x => tab fun j => rowRead (onPanel v (src j)) (pinOffset (pinAt S x))) := by
  simp only [numberedCombine,named_bank,put_slots,choice_cell,named_read]

theorem numbered_combine_mass (x₀ : Fin n) (S : Finset (Fin n))
    (src : J → Assembly n P) (tab : (J → Bool) → Bool) :
    panelMass (numberedCombine e x₀ S src tab) =
      2 + (∑ j, panelMass (src j)) + 2*Fintype.card (J → Bool)*(S.card+1) := by
  rw [numberedCombine,named_mass,put_mass _ _ _ _ (fun _ => choice_mass _ _ _)]

def decisionPanel (t : J → SourcePin n P) (f : (J → Bool) → Assembly n P) : Assembly n P :=
  bindTable e (fun j => PanelCode.mux (t j)) f

theorem decision_panel (v : OpenRows P) (t : J → SourcePin n P) (f : (J → Bool) → Assembly n P) :
    onPanel v (decisionPanel e t f) = onPanel v (f (fun j => portRead v (portLink (t j)))) := by
  apply bind_read e _ _ (onPanel v)
  intro j p q
  rw [onPanel,loadPanel,panelRun]
  cases portRead v (portLink (t j)) <;> rfl

theorem decision_mass (t : J → SourcePin n P) (f : (J → Bool) → Assembly n P) :
    panelMass (decisionPanel e t f) = ∑ b, panelMass (f b) :=
  bind_sum e _ _ panelMass (fun _ _ _ => rfl)

def numberedLookup (x₀ : Fin n) (S : Finset (Fin n)) (src : Assembly n P)
    (f : Fin n → Fin n → Bool) : Assembly n P :=
  namedBank oneBinder (fun _ => src) (gatherPanel x₀ S S (namedTap oneBinder () S) f)

theorem numbered_lookup (v : OpenRows P) (x₀ : Fin n) (S : Finset (Fin n)) (src : Assembly n P)
    (f : Fin n → Fin n → Bool) :
    onPanel v (numberedLookup x₀ S src f) =
      rowOf x₀ S (selectColumn S (fun x => rowRead (onPanel v src) (pinOffset (pinAt S x))) f) := by
  simp only [numberedLookup,named_bank,gather_read,named_read]

theorem numbered_lookup_mass (x₀ : Fin n) (S : Finset (Fin n)) (src : Assembly n P)
    (f : Fin n → Fin n → Bool) :
    panelMass (numberedLookup x₀ S src f) = 2 + panelMass src + (2+S.card+S.card) := by
  rw [numberedLookup,named_mass,gather_mass]; simp

end SparseFO
