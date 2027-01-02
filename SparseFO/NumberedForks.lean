module
public import SparseFO.NumberedChoices

@[expose] public section
open Function Finset
namespace SparseFO
variable {n k Q m : ℕ} {P J : Type} [Fintype J] [DecidableEq J]
    (e : BinderOrder J) (u : BinderOrder (Selection J k Q))

def numberedReply (d : BlockData n k) (f : PinMap n J P)
    (sub : ReplyBits J k Q → Assembly n P) : Assembly n P :=
  let _ : DecidableEq (Frozen J k Q) := sameFrozen
  decisionPanel u (fun b => freezePins d f b.1 (d.gone b.2)) (fun r => sub (curry r))

theorem numbered_reply (v : OpenRows P) (d : BlockData n k) (f : PinMap n J P)
    (sub : ReplyBits J k Q → Assembly n P) :
    onPanel v (numberedReply u d f sub) = onPanel v (sub (replyBits d (signals v f))) := by
  rw [numberedReply]
  let _ : DecidableEq (Frozen J k Q) := sameFrozen
  rw [decision_panel]
  apply congrArg (fun r => onPanel v (sub r))
  funext i z
  exact congrFun (congrFun (freeze_signals d f v (Q := Q)) i) (d.gone z)

open scoped Classical in
theorem numbered_reply_mass (d : BlockData n k) (f : PinMap n J P)
    (sub : ReplyBits J k Q → Assembly n P) :
    panelMass (numberedReply u d f sub) = ∑ r, panelMass (sub r) := by
  let _ : DecidableEq (Frozen J k Q) := sameFrozen
  rw [numberedReply,decision_mass]
  let z : (Selection J k Q → Bool) ≃ ReplyBits J k Q :=
    ⟨curry,uncurry,fun _ => rfl,fun _ => rfl⟩
  apply Fintype.sum_equiv z
  intro a; rfl

def tapped (S : Finset (Fin n)) : PinMap n J (Fin (Fintype.card J)) :=
  fun i x => namedTap e i S x

omit [DecidableEq J] in
theorem tapped_signals (S : Finset (Fin n)) (v : OpenRows P) (f : J → Assembly n P) :
    signals (namedRows e v f) (tapped e S) =
      fun j x => rowRead (onPanel v (f j)) (pinOffset (pinAt S x)) := by
  funext j x
  exact named_read e v f j S x

def numberedFork (x₀ : Fin n) (S : Finset (Fin n)) (d : Fin m → BlockData n k)
    (route : Fin n → Fin m) (which : Fin n → Option (Fin k)) (src : J → Assembly n P)
    (sub : Fin m → Option (Fin k) → ReplyBits J k Q →
      PinMap n (Frozen J k Q) (Fin (Fintype.card J)) → Assembly n (Fin (Fintype.card J))) :
    Assembly n P :=
  let f := tapped e S
  namedBank e src (namedBank (pairBinder m k) (fun b =>
    numberedReply u (d b.1) f fun r => sub b.1 b.2 r (freezePins (d b.1) f))
    (putSlots x₀ S fun x => .wire (namedTap (pairBinder m k)
      (route x,which x) (d (route x)).child x)))

theorem numbered_fork (x₀ : Fin n) (S : Finset (Fin n)) (d : Fin m → BlockData n k)
    (route : Fin n → Fin m) (which : Fin n → Option (Fin k)) (src : J → Assembly n P)
    (sub : Fin m → Option (Fin k) → ReplyBits J k Q →
      PinMap n (Frozen J k Q) (Fin (Fintype.card J)) → Assembly n (Fin (Fintype.card J)))
    (v : OpenRows P) :
    let w := namedRows e v src
    let f := tapped e S
    let jobs := fun i z => sub i z (replyBits (d i) (signals w f)) (freezePins (d i) f)
    onPanel v (numberedFork e u x₀ S d route which src sub) =
      rowOf x₀ S fun x => rowRead (onPanel w (jobs (route x) (which x)))
        (pinOffset (pinAt (d (route x)).child x)) := by
  simp only [numberedFork,named_bank,put_slots,linkCell,evalCell,named_read,numbered_reply]

open scoped Classical in
theorem numbered_fork_mass (x₀ : Fin n) (S : Finset (Fin n)) (d : Fin m → BlockData n k)
    (route : Fin n → Fin m) (which : Fin n → Option (Fin k)) (src : J → Assembly n P)
    (sub : Fin m → Option (Fin k) → ReplyBits J k Q →
      PinMap n (Frozen J k Q) (Fin (Fintype.card J)) → Assembly n (Fin (Fintype.card J))) :
    panelMass (numberedFork e u x₀ S d route which src sub) =
      2 + (∑ j, panelMass (src j)) +
        (2 + (∑ i, ∑ z, ∑ r, panelMass (sub i z r (freezePins (d i) (tapped e S)))) +
        2*(S.card+1)) := by
  simp only [numberedFork,named_mass,numbered_reply_mass,Fintype.sum_prod_type]
  rw [put_mass _ _ _ 2 (fun _ => rfl)]

end SparseFO
