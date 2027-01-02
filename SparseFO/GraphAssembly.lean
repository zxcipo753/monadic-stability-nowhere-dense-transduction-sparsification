module
public import SparseFO.ScanSites

@[expose] public section
open Function Finset
namespace SparseFO
open scoped Classical
noncomputable section
variable {n k m l Q : ℕ} {P I J : Type} {E : Fin n → Fin n → Prop} {g : BitStore}
    {S C T : Finset (Fin n)}

def graphAssembly (p : GraphQuestion P k) (s : Simple E) (g : BitStore) : Assembly n P :=
  if t : 0 < n then
    let z := emitQuestion p
    let H := FreshRun E (3*Radius z.1) univ
    let x : Fin n := ⟨0,t⟩
    finishPanel x (arrayScan g s (requestedRadius p s) x
      (z.2 (rankDepth s H)) H (externalPins n P))
  else .put (.wire (.fixed (emptyQuestion p))) []

theorem radius_ready (p : GraphQuestion P k) (s : Simple E) :
    let z := emitQuestion p
    let H := FreshRun E (3*Radius z.1) univ
    Span z.1 ≤ requestedRadius p s ∧
      recipeSize (z.2 (rankDepth s H)) ≤ requestedRadius p s := by
  simp only [requestedRadius,callWidth]
  have l := span_radius (emitQuestion p).1
  have t := Nat.le_mul_of_pos_left (3*Radius (emitQuestion p).1+2)
    (by omega : 0 < rankDepth s (FreshRun E (3*Radius (emitQuestion p).1) univ)+1)
  omega

theorem graph_assembly (p : GraphQuestion P k) (s : Simple E) (e : ShowsGraph g E) :
    graphAssembly p s g = questionPanel p s := by
  obtain ⟨u,t⟩ := radius_ready p s
  rw [graphAssembly,questionPanel,writeAnswers]
  split
  · dsimp only
    rw [array_scan e s u _ _ _ _ t]; rfl
  rfl

def graphStores (p : GraphQuestion P k) (s : Simple E) (g : BitStore) :=
  if 0 < n then
    let z := emitQuestion p
    let H := FreshRun E (3*Radius z.1) univ
    scanSites g s (requestedRadius p s) (z.2 (rankDepth s H)) H
  else 0

theorem graph_stores (p : GraphQuestion P k) (s : Simple E) (e : ShowsGraph g E) :
    graphStores p s g ≤ 16*(materialize p (fun _ => 0) s * cellWidth p (fun _ => 0) s) := by
  rw [graphStores]
  split
  · apply (scan_sites e _ _ _ _).trans
    apply Nat.mul_le_mul_left
    apply le_trans _ (Nat.le_mul_of_pos_right _ (by unfold cellWidth BinaryLength; omega))
    simp only [materialize,requestedRadius]
    omega
  exact Nat.zero_le _

def storeTime (p : GraphQuestion P k) (s : Simple E) (g : BitStore) :=
  let z := graphStores p s g
  32*z*BinaryLength (5*z+n+1)

end
end SparseFO
