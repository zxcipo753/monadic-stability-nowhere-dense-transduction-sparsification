module
public import SparseFO.HalvesWork
public import SparseFO.InducedAccess

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {K : ∀ X : Type, (X → X → Prop) → Prop} {n : ℕ}

def orderAccess (A : AdjLists n) (r : ℕ) :=
  halvesWork (ballBits A r) (List.finRange n) (BinaryLength n) (List.finRange n)

theorem order_access (nd : NowhereDense K) (r : ℕ) {ε : ℝ} (eps : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n (G : Fin n → Fin n → Prop) (A : AdjLists n),
      SubgraphFamily K _ G → Simple G → ListsFor G A →
        (orderAccess A r : ℝ) ≤ D*((n:ℝ)+1)^ε * (n:ℝ)^2 := by
  let δ := ε/15
  have p : 0 < δ := by unfold δ; positivity
  obtain ⟨C,nn,h⟩ := ball_traces nd r p
  let B := 14*(C+2)*(1/(δ*Real.log 2)+1)^2
  refine ⟨186*B^5,by unfold B; positivity,?_⟩
  intro n G A m s v
  have t := ball_slope (R := ClosedBall G r) nn p (h _ G m s)
  rw [← ball_bits v] at t
  have full : @List.toFinset (Fin n) (fun i j => Classical.propDecidable (i = j))
      (List.finRange n) = univ := by
    rw [Subsingleton.elim (fun i j : Fin n => Classical.propDecidable (i = j)) (instDecidableEqFin n)]
    ext i; simp
  have z := order_work _ (List.nodup_finRange n) full t (Nat.succ_pos _)
    (List.finRange n) (List.nodup_finRange _)
  simp only [List.length_finRange,Fintype.card_fin] at z
  apply (Nat.cast_le (α := ℝ)).mpr z |>.trans
  push_cast
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (run_bound p nn n) 5)
      (by positivity)) (by positivity)).trans
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ (n:ℝ)+1),
    show (δ+δ+δ)*(↑(5:ℕ):ℝ) = ε by unfold δ; push_cast; ring]
  exact le_of_eq (by unfold B; ring)

def nodeAccess (E : Fin n → Fin n → Prop) (S : Finset (Fin n)) (r : ℕ) :=
  inducedAccess E S r + orderAccess (localLists E S) r

theorem node_access (nd : NowhereDense K) (r : ℕ) {δ : ℝ} (p : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → Simple E →
      ∀ S, (nodeAccess E S r : ℝ) ≤ C*((n:ℝ)+1)^δ * (S.card:ℝ)^2 := by
  obtain ⟨A,a,h⟩ := induced_access nd r p
  obtain ⟨B,b,t⟩ := order_access nd r p
  refine ⟨A+B,by positivity,?_⟩
  intro n E mem s S
  have sub : SubgraphFamily K _ (localEdge E S) :=
    ⟨_,_,⟨fun i => (localNumbers S i).val, Subtype.val_injective.comp
      (localNumbers S).injective⟩,mem,fun _ _ u => u⟩
  have good : Simple (localEdge E S) := ⟨fun _ => s.1 _,fun _ _ => s.2 _ _⟩
  rw [nodeAccess,Nat.cast_add,add_mul,add_mul]
  apply add_le_add (h _ E mem s S)
  apply (t _ _ _ sub good (local_lists E S)).trans
  have le : S.card ≤ n := by simpa using card_le_univ S
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (add_le_add_left (Nat.cast_le.mpr le) 1) p.le) b)
      (by positivity)

end
end SparseFO
