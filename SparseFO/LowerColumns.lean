module
public import SparseFO.PanelFork

@[expose] public section
open Finset Function
open scoped Classical
namespace SparseFO
noncomputable section
variable {n Q k : ℕ} {P I J D R : Type}

def combinePanel [Fintype J] (x₀ : Fin n) (S : Finset (Fin n)) (jobs : J → Assembly n P)
    (table : (J → Bool) → Bool) : Assembly n P :=
  joinBank jobs (putSlots x₀ S (fun x => muxCell (fun j => bankTap j S x) table))

def lookupPanel (x₀ : Fin n) (S A : Finset (Fin n)) (job : Assembly n P)
    (f : Fin n → Fin n → Bool) : Assembly n P :=
  joinBank (fun _ : Unit => job) (gatherPanel x₀ S A (bankTap () A) f)

theorem combine_panel [Fintype J] (v : OpenRows P) (x₀ : Fin n) (S : Finset (Fin n))
    (f : J → Assembly n P) (table : (J → Bool) → Bool) :
    onPanel v (combinePanel x₀ S f table) =
      rowOf x₀ S (fun x => table fun j => rowRead (onPanel v (f j)) (pinOffset (pinAt S x))) := by
  simp only [combinePanel,join_read,put_slots,mux_read,bank_read]

theorem lookup_panel (v : OpenRows P) (x₀ : Fin n) (S A : Finset (Fin n)) (job : Assembly n P)
    (f : Fin n → Fin n → Bool) :
    onPanel v (lookupPanel x₀ S A job f) =
      rowOf x₀ S (selectColumn A (fun x => rowRead (onPanel v job) (pinOffset (pinAt A x))) f) := by
  simp only [lookupPanel,join_read,gather_read,bank_read]

theorem combine_mass [Fintype J] (x₀ : Fin n) (S : Finset (Fin n))
    (f : J → Assembly n P) (table : (J → Bool) → Bool) :
    panelMass (combinePanel x₀ S f table) =
      2 + (∑ j, panelMass (f j)) + 2*Fintype.card (J → Bool)*(S.card+1) := by
  rw [combinePanel,join_mass,put_mass _ _ _ _ (fun _ => mux_mass _ _)]

theorem lookup_mass (x₀ : Fin n) (S A : Finset (Fin n)) (job : Assembly n P)
    (f : Fin n → Fin n → Bool) :
    panelMass (lookupPanel x₀ S A job f) = 2 + panelMass job + (2+A.card+S.card) := by
  rw [lookupPanel,join_mass (J := Unit),gather_mass]; simp

def lowerRows (x₀ : Fin n) : {P I : Type} → MarkProgram n Q P → Finset (Fin n) →
    PinMap n P I → Assembly n I
  | _,_,.read j,S,f => putSlots x₀ S (fun x => .wire (f j x))
  | _,_,@MarkProgram.combine _ _ _ _ _ src tab,S,f => combinePanel x₀ S (fun j => lowerRows x₀ (src j) S f) tab
  | _,_,.any A src,S,f => lookupPanel x₀ S A (lowerRows x₀ src A f) (fun _ _ => true)
  | _,_,.around A near src,S,f => lookupPanel x₀ S A (lowerRows x₀ src A f) near
  | _,_,@MarkProgram.split _ _ _ _ _ _ _ _ d route which src sub,S,f =>
    forkPanel x₀ S d route which (fun j => lowerRows x₀ (src j) S f)
      (fun i z r g => lowerRows x₀ (sub i z r) (d i).child g)

theorem old_signals [Fintype J] (S : Finset (Fin n)) (v : OpenRows P) (f : J → Assembly n P) :
    signals (runBank v f) (bankPins J S) =
      fun j x => rowRead (onPanel v (f j)) (pinOffset (pinAt S x)) := by
  funext j x
  exact bank_read v f j S x

theorem columns_stored {B : Type} [Fintype J] (f : J → B) : storedArray f = f :=
  funext (stored_array f)

theorem lower_rows (x₀ : Fin n) (p : MarkProgram n Q P) (S : Finset (Fin n)) (f : PinMap n P I)
    (v : OpenRows I) (x : Fin n) :
    rowRead (onPanel v (lowerRows x₀ p S f)) (pinOffset (pinAt S x)) =
      columnRun x₀ p S (signals v f) x := by
  induction p generalizing I S x with
  | read j =>
    rw [lowerRows,put_slots,row_read,columnRun]
    rfl
  | combine src tab ih =>
    simp only [lowerRows,combine_panel,row_read,ih,columnRun,columns_stored]
  | any A p ih =>
    simp only [lowerRows,lookup_panel,row_read,ih,columnRun,gather_any]
  | around A near p ih =>
    simp only [lowerRows,lookup_panel,row_read,ih,columnRun]
  | split d route which src sub ih child =>
    simp only [lowerRows,fork_read,row_read,old_signals,ih,child,freeze_signals,
      columnRun,columns_stored]

end
end SparseFO
