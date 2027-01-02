module
public import SparseFO.PanelMachine

@[expose] public section
open Finset Function
open scoped Classical
namespace SparseFO
noncomputable section
variable {n Q k : ℕ} {P I J D R : Type}

def putSlots (x₀ : Fin n) (S : Finset (Fin n)) (e : Fin n → CellMux P (PinCode n)) :
    Assembly n P := .put (e x₀) ((visibleNames S).map e)

theorem put_slots (v : OpenRows P) (x₀ : Fin n) (S : Finset (Fin n))
    (e : Fin n → CellMux P (PinCode n)) :
    onPanel v (putSlots x₀ S e) = rowOf x₀ S (fun x => evalCell v (linkCell (e x))) := by
  simp only [onPanel,putSlots,loadPanel,panelRun,rowOf,List.map_map,comp_def]

theorem put_mass (x₀ : Fin n) (S : Finset (Fin n)) (e : Fin n → CellMux P (PinCode n))
    (b : ℕ) (t : ∀ x, cellMass (e x) = b) :
    panelMass (putSlots x₀ S e) = b*(S.card+1) := by
  rw [putSlots,panelMass,t,List.map_map]
  have h (l : List (Fin n)) : (l.map (cellMass ∘ e)).sum = b*l.length := by
    induction l with
    | nil => simp
    | cons i l ih => simp [t,ih,mul_add,add_comm]
  rw [h,visible_length,mul_add,mul_one,add_comm]

variable [Fintype J]

def addressNo (j : J) := Fintype.equivFin J j

def joinBank (f : J → Assembly n P) (q : Assembly n (Fin (Fintype.card J))) : Assembly n P :=
  .bank _ (fun i => f ((Fintype.equivFin J).symm i)) q

def runBank (v : OpenRows P) (f : J → Assembly n P) : OpenRows (Fin (Fintype.card J)) :=
  fun i => rowRead (onPanel v (f ((Fintype.equivFin J).symm i)))

theorem join_read (v : OpenRows P) (f : J → Assembly n P)
    (q : Assembly n (Fin (Fintype.card J))) :
    onPanel v (joinBank f q) = onPanel (runBank v f) q := by
  simp only [onPanel,joinBank,loadPanel,panelRun,port_vector]; rfl

theorem join_mass (f : J → Assembly n P) (q : Assembly n (Fin (Fintype.card J))) :
    panelMass (joinBank f q) = 2 + (∑ j, panelMass (f j)) + panelMass q := by
  rw [joinBank,panelMass]
  congr 2
  exact Fintype.sum_equiv (Fintype.equivFin J).symm _ _ fun _ => rfl

def bankTap (j : J) (S : Finset (Fin n)) (x : Fin n) : SourcePin n (Fin (Fintype.card J)) :=
  .get (addressNo j) (pinAt S x)

theorem bank_read (v : OpenRows P) (f : J → Assembly n P) (j : J)
    (S : Finset (Fin n)) (x : Fin n) :
    portRead (runBank v f) (portLink (bankTap j S x)) =
      rowRead (onPanel v (f j)) (pinOffset (pinAt S x)) := by
  simp only [bankTap,portRead,portLink,runBank,addressNo,Equiv.symm_apply_apply]

def bankPins (J : Type) [Fintype J] (S : Finset (Fin n)) : PinMap n J (Fin (Fintype.card J)) :=
  fun j x => bankTap j S x

def muxCell (t : J → SourcePin n P) (tab : (J → Bool) → Bool) : CellMux P (PinCode n) :=
  tabulateBits (fun j => CellMux.mux (t j)) (fun b => .wire (.fixed (tab b)))

theorem mux_read (v : OpenRows P) (t : J → SourcePin n P) (tab : (J → Bool) → Bool) :
    evalCell v (linkCell (muxCell t tab)) = tab (fun j => portRead v (portLink (t j))) := by
  have e (j : J) (p q : CellMux P (PinCode n)) :
      evalCell v (linkCell (.mux (t j) p q)) = if portRead v (portLink (t j))
        then evalCell v (linkCell p) else evalCell v (linkCell q) := by
    rw [linkCell,evalCell]
    cases portRead v (portLink (t j)) <;> rfl
  exact all_bits_read (fun a => evalCell v (linkCell a)) (fun j => CellMux.mux (t j))
    _ e (fun b => .wire (.fixed (tab b)))

theorem mux_mass (t : J → SourcePin n P) (tab : (J → Bool) → Bool) :
    cellMass (muxCell t tab) = 2*Fintype.card (J → Bool) := by
  rw [muxCell,all_bits_sum cellMass _ (fun _ _ _ => rfl)]
  simp [cellMass,mul_comm]

def choosePanel (t : J → SourcePin n P) (f : (J → Bool) → Assembly n P) : Assembly n P :=
  tabulateBits (fun j => PanelCode.mux (t j)) f

theorem choose_panel (v : OpenRows P) (t : J → SourcePin n P)
    (f : (J → Bool) → Assembly n P) :
    onPanel v (choosePanel t f) = onPanel v (f (fun j => portRead v (portLink (t j)))) := by
  apply all_bits_read (onPanel v) (fun j => PanelCode.mux (t j))
  intro j p q
  rw [onPanel,loadPanel,panelRun]
  cases portRead v (portLink (t j)) <;> rfl

theorem choose_mass (t : J → SourcePin n P) (f : (J → Bool) → Assembly n P) :
    panelMass (choosePanel t f) = ∑ b, panelMass (f b) :=
  all_bits_sum panelMass _ (fun _ _ _ => rfl) f

end
end SparseFO
