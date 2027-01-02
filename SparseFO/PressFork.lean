module
public import SparseFO.PressPins

@[expose] public section
open Function Finset
namespace SparseFO
universe u

variable {n m k Q C : ℕ} {I J : Type} [Fintype J] [DecidableEq J]
    (e : BinderOrder J) (o : BinderOrder (Selection J k Q))

abbrev ForkCalls (J : Type) (k Q : ℕ) (A : Type u) :=
  Option (Fin k) → ReplyBits J k Q → A

def pressFork (g d : BitStore) (x : Fin n) (B : Array (List (Fin n))) (t : 0 < m)
    (a : Fin m → BlockImage n) (jobs : J → Press n (Assembly n I))
    (sub : Fin m → ForkCalls J k Q (Press n (Assembly n (Fin (Fintype.card J))))) :=
  pressBank e jobs (pressBank (pairBinder m k)
    (fun i => pressReply e o g d x (a i.1) (sub i.1 i.2))
    (pressSlots x d (fun y => pressWire (routePin d x B t a k y))))

def forkFile (g d : BitStore) (x : Fin n) (B : Array (List (Fin n))) (t : 0 < m)
    (a : Fin m → BlockImage n) (src : J → Assembly n I)
    (f : Fin m → ForkCalls J k Q (Assembly n (Fin (Fintype.card J)))) :=
  let z := fun i => (a i).data g x k
  let route := fun y => (routeIndex m d B y).getD ⟨0,t⟩
  numberedFork e o x (readSet n d) z route (fun y => dropIndex (z (route y)) y)
    src (fun i j r _ => f i j r)

open scoped Classical in
theorem press_fork (g d : BitStore) (x : Fin n) (B : Array (List (Fin n))) (t : 0 < m)
    (a : Fin m → BlockImage n) (jobs : J → Press n (Assembly n I))
    (sub : Fin m → ForkCalls J k Q (Press n (Assembly n (Fin (Fintype.card J)))))
    (src : J → Assembly n I) (f : Fin m → ForkCalls J k Q (Assembly n (Fin (Fintype.card J))))
    (p : J → ℕ) (q : Fin m → ForkCalls J k Q ℕ)
    (old : ∀ i, Makes C (p i) (jobs i) (src i))
    (child : ∀ i j r, Makes C (q i j r) (sub i j r) (f i j r))
    (u : PressShortOrder B m) (big : 8*n+2*k+8 ≤ C) :
    let job := pressFork e o g d x B t a jobs sub
    let y := forkFile e o g d x B t a src f
    job.out = y ∧ job.cost+(C-2) ≤ (∑ j, p j)+(∑ i, ∑ z, ∑ r, q i z r)+C*positions y := by
  let z := fun i => (a i).data g x k
  let route := fun y => (routeIndex m d B y).getD ⟨0,t⟩
  let pin := fun y => namedTap (pairBinder m k) (route y,dropIndex (z (route y)) y)
    (z (route y)).child y
  have wires (y) : (routePin d x B t a k y).out = pin y ∧ (routePin d x B t a k y).cost ≤ C :=
    ⟨(route_pin g d x B t a k y u).1,(route_pin g d x B t a k y u).2.trans big⟩
  have back := press_slots x d _ _ (fun y => press_wire _ _ (wires y) (by omega)) (by omega)
  have bank := press_bank (pairBinder m k) _ _ _ _ (fun i => ∑ r, q i.1 i.2 r)
    (fun i => press_reply e o g d x (a i.1) _ _ _ (child i.1 i.2) (by omega)) back (by omega)
  rw [Fintype.sum_prod_type,add_zero] at bank
  obtain ⟨eq,bound⟩ := bank_account e jobs _ src _ p old bank (by omega)
  exact ⟨eq,(Nat.le_add_right _ _).trans bound⟩

end SparseFO
