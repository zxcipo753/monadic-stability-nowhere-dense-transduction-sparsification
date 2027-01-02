module
public import SparseFO.PreparationTraffic

@[expose] public section
open Function Finset
namespace SparseFO
noncomputable section
variable {n k : ℕ} {P : Type} {E : Fin n → Fin n → Prop} {g : BitStore}
    {K : ∀ X : Type, (X → X → Prop) → Prop}

def preparationCells (fee : ℕ → ℕ) (s : Simple E) (g : BitStore) (p : GraphQuestion P k)
    (c : CodeOrders n g p) := readTraffic s g p + buildTraffic fee n g p c

def preparationTime (fee : ℕ → ℕ) (s : Simple E) (g : BitStore) (p : GraphQuestion P k)
    (c : CodeOrders n g p) :=
  let v := preparationCells fee s g p c
  32*v*BinaryLength (5*v+n+1)

theorem preparation_cells (p : GraphQuestion P k) (small : k ≤ 1) (fee : ℕ → ℕ)
    (nd : NowhereDense K) {δ : ℝ} (pos : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → ∀ s : Simple E,
      ∀ g, ShowsGraph g E → ∀ c : CodeOrders n g p,
        (preparationCells fee s g p c:ℝ) ≤ C*((n:ℝ)+1)^(2+δ) := by
  obtain ⟨A,a,t⟩ := (cached_evaluation p small).2 (fun _ => 0) K nd _ pos
  obtain ⟨B,b,y⟩ := question_mass p small nd pos
  obtain ⟨D,h⟩ := bounded_startup nd (emitQuestion p).1 fee
  refine ⟨72*A+((D:ℝ)+1)*(8*B),by positivity,?_⟩
  intro n E m s g e c
  rw [preparationCells,Nat.cast_add,add_mul]
  apply add_le_add
  · have z := Nat.cast_le (α := ℝ) |>.mpr (read_traffic e s p)
    rw [Nat.cast_mul,Nat.cast_ofNat] at z
    rw [mul_assoc]
    exact z.trans (mul_le_mul_of_nonneg_left (t n E m s).1 (by positivity))
  have z := Nat.cast_le (α := ℝ) |>.mpr (build_traffic e s fee p c)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at z
  apply z.trans
  rw [mul_assoc]
  apply mul_le_mul (by exact_mod_cast Nat.add_le_add_right (h _ _ m s) 1) _ (by positivity) (by positivity)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (y _ _ m s)
    (by positivity : (0:ℝ) ≤ 8)) (by positivity : 0 ≤ (n:ℝ)+1)).trans
  conv => rhs; rw [show (2:ℝ)+δ = 1+(1+δ) by ring,Real.rpow_add (by positivity),Real.rpow_one]
  exact le_of_eq (by ring)

theorem preparation_time (p : GraphQuestion P k) (small : k ≤ 1) (fee : ℕ → ℕ)
    (nd : NowhereDense K) {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → ∀ s : Simple E,
      ∀ g, ShowsGraph g E → ∀ c : CodeOrders n g p,
        (preparationTime fee s g p c:ℝ) ≤ C*((n:ℝ)+1)^(2+ε) := by
  obtain ⟨A,a,t⟩ := preparation_cells p small fee nd (half_pos pos)
  obtain ⟨B,b,w⟩ := directory_width_bound (half_pos pos) a
  refine ⟨32*(A*B),by positivity,?_⟩
  intro n E m s g e c
  have u := t n E m s g e c
  rw [preparationTime,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,mul_assoc,mul_assoc 32]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (mul_le_mul u (w _ _ u) (by positivity) (by positivity)).trans
  rw [mul_mul_mul_comm,← Real.rpow_add (by positivity),show (2:ℝ)+ε/2+ε/2 = 2+ε by ring]

end
end SparseFO
