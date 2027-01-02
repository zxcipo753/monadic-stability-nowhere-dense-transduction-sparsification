module
public import SparseFO.PressRoute

@[expose] public section
open Function Finset
namespace SparseFO


variable {n m C k Q : ℕ} {J : Type} [Fintype J] (e : BinderOrder J)

def freezeJob (g d : BitStore) (x : Fin n) (a : BlockImage n) :
    PinJobs n (Frozen J k Q) (Fin (Fintype.card J))
  | .old i,y => scanPin (e i) d y
  | .member,y => (readOp (.bit a.cluster 0 y.val)).thenDo fun b => deposit (.fixed b)
  | .same z,y => deposit (.fixed (decide (y = a.pin x z)))
  | .neighbor z,y =>
    (readOp (.bit g y.val (a.pin x z).val)).thenDo fun b => deposit (.fixed b)
  | .ball z r,y =>
    (readOp (.near a.site r y (a.pin x z))).thenDo fun b => deposit (.fixed b)

theorem freeze_job (g d : BitStore) (x : Fin n) (a : BlockImage n) (big : 2*n+2 ≤ C) :
    PinBudget C (freezeJob (k := k) (Q := Q) e g d x a)
      (freezePins (a.data g x k) (tapped e (readSet n d))) := by
  intro j y
  cases j with
  | old i => exact ⟨(scan_pin (e i) d y).1,(scan_pin (e i) d y).2.le.trans big⟩
  | member =>
    have t : readStore a.cluster 0 y.val = decide (y ∈ readSet n a.cluster) :=
      Bool.eq_iff_iff.mpr (by simp [readSet,pickNames,MaskOp.eval,vector_read])
    exact ⟨congrArg WirePort.fixed t,show 2 ≤ C by omega⟩
  | same => exact ⟨rfl,show 1 ≤ C by omega⟩
  | neighbor | ball => exact ⟨rfl,show 2 ≤ C by omega⟩

def routePin (d : BitStore) (x : Fin n) (B : Array (List (Fin n))) (t : 0 < m)
    (a : Fin m → BlockImage n) (k : ℕ) (y : Fin n) :=
  (routeJob m d B y).thenDo fun i =>
    let j := i.getD ⟨0,t⟩
    (deletionJob (a j) x y k).thenDo fun z =>
      scanPin (pairBinder m k (j,z)) (a j).child y

theorem route_pin (g d : BitStore) (x : Fin n) (B : Array (List (Fin n))) (t : 0 < m)
    (a : Fin m → BlockImage n) (k : ℕ) (y : Fin n) (u : PressShortOrder B m) :
    let j := (routeIndex m d B y).getD ⟨0,t⟩
    let w := (a j).data g x k
    (routePin d x B t a k y).out = namedTap (pairBinder m k) (j,dropIndex w y) w.child y ∧
    (routePin d x B t a k y).cost ≤ 8*n+2*k+8 := by
  intro j w
  rw [routePin,press_result,press_cost,(route_job d B y u).1]
  dsimp only
  rw [press_result,press_cost,(deletion_job _ _ _ g _).1,(deletion_job _ _ _ g _).2,
    (scan_pin _ _ _).1,(scan_pin _ _ _).2]
  have := (route_job d B y u).2
  exact ⟨rfl,by omega⟩

variable [DecidableEq J] (o : BinderOrder (Selection J k Q))

def pressReply (g d : BitStore) (x : Fin n) (a : BlockImage n)
    (sub : ReplyBits J k Q → Press n (Assembly n (Fin (Fintype.card J)))) :=
  let _ : DecidableEq (Frozen J k Q) := sameFrozen
  bindTable o (fun i => pressBranch (freezeJob e g d x a i.1 (a.pin x i.2)) PanelCode.mux)
    (fun r => sub (curry r))

open scoped Classical in
theorem press_reply (g d : BitStore) (x : Fin n) (a : BlockImage n)
    (sub : ReplyBits J k Q → Press n (Assembly n (Fin (Fintype.card J))))
    (f : ReplyBits J k Q → Assembly n (Fin (Fintype.card J))) (u : ReplyBits J k Q → ℕ)
    (h : ∀ r, Makes C (u r) (sub r) (f r)) (big : 2*n+2 ≤ C) :
    Makes C (∑ r, u r) (pressReply e o g d x a sub)
      (numberedReply o (a.data g x k) (tapped e (readSet n d)) f) := by
  let _ : DecidableEq (Frozen J k Q) := sameFrozen
  let z : (Selection J k Q → Bool) ≃ ReplyBits J k Q :=
    ⟨curry,uncurry,fun _ => rfl,fun _ => rfl⟩
  refine makes_extra (e := (∑ r, u (curry r))) ?_ (le_of_eq (Fintype.sum_equiv z _ _ fun _ => rfl))
  exact tree_account o _ _ PanelCode.mux positions _ _ (fun r => u (curry r)) (by omega)
    (fun i => freeze_job e g d x a big i.1 (a.pin x i.2)) mux_positions (fun r => h (curry r))

end SparseFO
