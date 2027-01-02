module
public import SparseFO.StoredPreprocessor

@[expose] public section
open Function Finset
namespace SparseFO
noncomputable section
variable {n k m : ℕ} {P : Type} {E : Fin n → Fin n → Prop} {g : BitStore}
    {K : ∀ X : Type, (X → X → Prop) → Prop}

def setupCells (fee : ℕ → ℕ) (n : ℕ) (g : BitStore) (f : P ≃ Fin m)
    (p : GraphQuestion P k) (c : CodeOrders n g p) :=
  let a := indexedPanel n g p c
  let t := writeObject n g f p c
  graphWalkVisits n g (Radius (emitQuestion p).1) + allDispatch n g p + siteTraffic n g p +
    buildTraffic fee n g p c + (assemblyMoves a+1+tapeTicks (fun _ => 0) (fun _ => 0) t)

def setupTime (fee : ℕ → ℕ) (n : ℕ) (g : BitStore) (f : P ≃ Fin m)
    (p : GraphQuestion P k) (c : CodeOrders n g p) :=
  let v := setupCells fee n g f p c
  32*v*BinaryLength (5*v+n+1)

theorem setup_cells (e : ShowsGraph g E) (s : Simple E) (fee : ℕ → ℕ)
    (f : P ≃ Fin m) (p : GraphQuestion P k) (c : CodeOrders n g p) :
    setupCells fee n g f p c ≤ 6 * preparationCells fee s g p c := by
  let y := indexedPanel n g p c
  let v := panelVisits (fun _ => 0) (fun _ => 0) y
  have b : v+1 ≤ buildTraffic fee n g p c :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have z := (stack_ticks y (fun j => (f j).val)).2
  rw [setupCells,site_traffic e s p,preparationCells,readTraffic]
  dsimp only [writeObject,y,v] at *
  omega

theorem setup_time (f : P ≃ Fin m) (p : GraphQuestion P k) (small : k ≤ 1)
    (fee : ℕ → ℕ) (nd : NowhereDense K) {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → Simple E →
      ∀ g, ShowsGraph g E → ∀ c : CodeOrders n g p,
        (setupTime fee n g f p c:ℝ) ≤ C*((n:ℝ)+1)^(2+ε) := by
  obtain ⟨A,a,t⟩ := preparation_cells p small fee nd (half_pos pos)
  obtain ⟨B,b,w⟩ := directory_width_bound (half_pos pos) (by positivity : (0:ℝ) ≤ 6*A)
  refine ⟨32*(6*A*B),by positivity,?_⟩
  intro n E m s g e c
  have j := Nat.cast_le (α := ℝ) |>.mpr (setup_cells e s fee f p c)
  rw [Nat.cast_mul,Nat.cast_ofNat] at j
  have u := j.trans (mul_le_mul_of_nonneg_left (t n E m s g e c) (by positivity))
  rw [← mul_assoc] at u
  rw [setupTime,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,mul_assoc,mul_assoc 32]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (mul_le_mul u (w _ _ u) (by positivity) (by positivity)).trans
  rw [mul_mul_mul_comm,← Real.rpow_add (by positivity),show (2:ℝ)+ε/2+ε/2 = 2+ε by ring]

end
end SparseFO
