module
public import SparseFO.PanelMinimum
public import SparseFO.ColumnRun

@[expose] public section
open Finset Function
open scoped Classical
namespace SparseFO
noncomputable section
variable {n Q k : ℕ} {P I J D R : Type}

def freezePins (d : BlockData n k) (f : PinMap n J P) : PinMap n (Frozen J k Q) P
  | .old j => f j
  | .member => fun x => .fixed (decide (x ∈ d.cluster))
  | .same z => fun x => .fixed (decide (x = d.gone z))
  | .neighbor z => fun x => .fixed (d.edge x (d.gone z))
  | .ball z r => fun x => .fixed (d.near r x (d.gone z))

theorem freeze_signals (d : BlockData n k) (f : PinMap n J P) (v : OpenRows P) :
    signals v (freezePins (Q := Q) d f) = frozenBits d (signals v f) := by
  funext i x
  cases i <;> rfl

variable [Fintype J]

def replyPanel (d : BlockData n k) (f : PinMap n J P)
    (sub : ReplyBits J k Q → Assembly n P) : Assembly n P :=
  choosePanel (fun b : Frozen J k Q × Fin k => freezePins d f b.1 (d.gone b.2))
    (fun r => sub (curry r))

theorem reply_read (v : OpenRows P) (d : BlockData n k) (f : PinMap n J P)
    (sub : ReplyBits J k Q → Assembly n P) :
    onPanel v (replyPanel d f sub) = onPanel v (sub (replyBits d (signals v f))) := by
  rw [replyPanel,choose_panel]
  apply congrArg (fun r => onPanel v (sub r))
  funext i z
  exact congrFun (congrFun (freeze_signals d f v (Q := Q)) i) (d.gone z)

theorem reply_mass (d : BlockData n k) (f : PinMap n J P)
    (sub : ReplyBits J k Q → Assembly n P) :
    panelMass (replyPanel d f sub) = ∑ r, panelMass (sub r) := by
  rw [replyPanel,choose_mass]
  let _ : DecidableEq (Frozen J k Q × Fin k) := fun _ _ => Classical.propDecidable _
  let e : ((Frozen J k Q × Fin k) → Bool) ≃ ReplyBits J k Q :=
    ⟨curry,uncurry,fun _ => rfl,fun _ => rfl⟩
  exact Fintype.sum_equiv e (fun r => panelMass (sub (curry r))) (fun r => panelMass (sub r)) (fun _ => rfl)

def forkPanel [Fintype I] (x₀ : Fin n) (S : Finset (Fin n)) (d : I → BlockData n k)
    (route : Fin n → I) (which : Fin n → Option (Fin k)) (src : J → Assembly n P)
    (sub : I → Option (Fin k) → ReplyBits J k Q →
      PinMap n (Frozen J k Q) (Fin (Fintype.card J)) → Assembly n (Fin (Fintype.card J))) :
    Assembly n P :=
  let f := bankPins J S
  joinBank src (joinBank (fun b : I × Option (Fin k) =>
    replyPanel (d b.1) f fun r => sub b.1 b.2 r (freezePins (d b.1) f))
    (putSlots x₀ S fun x => .wire (bankTap (route x,which x) (d (route x)).child x)))

theorem fork_read [Fintype I] (x₀ : Fin n) (S : Finset (Fin n)) (d : I → BlockData n k)
    (route : Fin n → I) (which : Fin n → Option (Fin k)) (src : J → Assembly n P)
    (sub : I → Option (Fin k) → ReplyBits J k Q →
      PinMap n (Frozen J k Q) (Fin (Fintype.card J)) → Assembly n (Fin (Fintype.card J)))
    (v : OpenRows P) :
    let w := runBank v src
    let f := bankPins J S
    let jobs := fun i z => sub i z (replyBits (d i) (signals w f)) (freezePins (d i) f)
    onPanel v (forkPanel x₀ S d route which src sub) =
      rowOf x₀ S fun x => rowRead (onPanel w (jobs (route x) (which x)))
        (pinOffset (pinAt (d (route x)).child x)) := by
  simp only [forkPanel,join_read,put_slots,linkCell,evalCell,bank_read,reply_read]

theorem fork_mass [Fintype I] (x₀ : Fin n) (S : Finset (Fin n)) (d : I → BlockData n k)
    (route : Fin n → I) (which : Fin n → Option (Fin k)) (src : J → Assembly n P)
    (sub : I → Option (Fin k) → ReplyBits J k Q →
      PinMap n (Frozen J k Q) (Fin (Fintype.card J)) → Assembly n (Fin (Fintype.card J))) :
    panelMass (forkPanel x₀ S d route which src sub) =
      2 + (∑ j, panelMass (src j)) +
        (2 + (∑ i, ∑ z, ∑ r, panelMass (sub i z r (freezePins (d i) (bankPins J S)))) +
        2*(S.card+1)) := by
  simp only [forkPanel,join_mass,reply_mass,Fintype.sum_prod_type]
  rw [put_mass _ _ _ 2 (fun _ => rfl)]

end
end SparseFO
