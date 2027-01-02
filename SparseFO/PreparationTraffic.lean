module
public import SparseFO.DispatchVisits
public import SparseFO.PhysicalPrice
public import SparseFO.GraphJourney

@[expose] public section
open Function Finset
namespace SparseFO
noncomputable section
variable {n k : ℕ} {P : Type} {E : Fin n → Fin n → Prop} {g : BitStore}

def allDispatch (n : ℕ) (g : BitStore) (p : GraphQuestion P k) :=
  if t : 0 < n then
    dispatchVisits n g ⟨0,t⟩ ((emitQuestion p).2 (readDepth n g p))
      Fin.elim0 (bitRow fun _ : Fin n => true)
  else 0

theorem all_dispatch (e : ShowsGraph g E) (s : Simple E) (p : GraphQuestion P k) :
    allDispatch n g p ≤ 24*materialize p (fun _ => 0) s := by
  rw [allDispatch,read_depth e s p]
  split
  next t =>
    let Q := (emitQuestion p).1
    let H := FreshRun E (3*Radius Q) univ
    let b := callWidth p (fun _ => 0) (rankDepth s H)
    have h : (0+rankDepth s H+1)*(3*Radius Q+2) ≤ b-2 := by
      rw [zero_add]
      simp only [b,Q,callWidth]
      omega
    have v : bitRow (fun _ : Fin n => true) = maskWord univ := bit_row (by simp)
    rw [v]
    apply (dispatch_visits e s _ _ H Fin.elim0 (fun i => i.elim0) h).trans
    apply Nat.mul_le_mul_left
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  exact Nat.zero_le _

/-- Charge a complete ambient scan at every constructor, wire, bank slot,
truth-table node and row entry. Tag lookups, reconstruction of finite keys
and all formula-only loops can additionally take depth-dependent time per
visit. The allowance does not affect the code or the choice of depth. -/
def buildTraffic (fee : ℕ → ℕ) (n : ℕ) (g : BitStore) (p : GraphQuestion P k)
    (c : CodeOrders n g p) :=
  let y := indexedPanel n g p c
  let v := panelVisits (fun _ => 0) (fun _ => 0) y
  (fee (readDepth n g p)+1)*((n+1)*(v+1))

theorem build_traffic (e : ShowsGraph g E) (s : Simple E) (fee : ℕ → ℕ)
    (p : GraphQuestion P k) (c : CodeOrders n g p) :
    buildTraffic fee n g p c ≤ (fee (graphDepth (emitQuestion p).1 s)+1)*
      ((n+1)*(8*panelMass (questionPanel p s))) := by
  have z := panel_visits (fun _ => 0) (fun _ => 0)
    (b := 2) (fun _ => le_rfl) (fun _ => by decide) le_rfl (indexedPanel n g p c)
  rw [(indexed_panel e s p c).1] at z
  unfold buildTraffic
  dsimp only
  rw [read_depth e s p]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ((Nat.add_le_add_left (by decide : 1 ≤ 2) _).trans z))

def readTraffic (s : Simple E) (g : BitStore) (p : GraphQuestion P k) :=
  graphWalkVisits n g (Radius (emitQuestion p).1) + allDispatch n g p + graphStores p s g

theorem read_traffic (e : ShowsGraph g E) (s : Simple E) (p : GraphQuestion P k) :
    readTraffic s g p ≤ 72*(materialize p (fun _ => 0) s * cellWidth p (fun _ => 0) s) := by
  have a := graph_walk_visits e s p
  have b := all_dispatch e s p
  have c := graph_stores p s e
  have t := Nat.le_mul_of_pos_right (materialize p (fun _ => 0) s)
    (show 0 < cellWidth p (fun _ => 0) s by unfold cellWidth BinaryLength; omega)
  unfold readTraffic
  omega

end
end SparseFO
