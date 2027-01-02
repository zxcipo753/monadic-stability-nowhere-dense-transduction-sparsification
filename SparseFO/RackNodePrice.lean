module
public import SparseFO.RackVolumes

@[expose] public section
open Function Finset
namespace SparseFO

open scoped Classical
variable (b : ℕ → ℕ) (r d : ℕ) {n : ℕ} {G : Fin n → Fin n → Prop}

def greedyPrice (r d : ℕ) := 186*(crossingPrice b r (finer 4 d))^5

theorem greedy_price (s : Simple G) (m : BudgetGraph b G) {A : AdjLists n} (v : ListsFor G A) :
    (orderAccess A r : ℝ) ≤ greedyPrice b r d*((n:ℝ)+1)^tolerance d * (n:ℝ)^2 := by
  let j := finer 2 (finer 4 d)
  let δ := tolerance j
  have p : 0 < δ := (tolerance_range _).1
  let C : ℝ := ballPrice b r j
  have nn : 0 ≤ C := Nat.cast_nonneg _
  have t := ball_slope (R := ClosedBall G r) nn p (ball_price b r j G s m)
  rw [← ball_bits v] at t
  have full : @List.toFinset (Fin n) (fun i j => Classical.propDecidable (i = j))
      (List.finRange n) = univ := by
    rw [Subsingleton.elim (fun i j : Fin n => Classical.propDecidable (i = j)) (instDecidableEqFin n)]
    ext i; simp
  have z := order_work _ (List.nodup_finRange n) full t (Nat.succ_pos _)
    (List.finRange n) (List.nodup_finRange _)
  simp only [List.length_finRange,Fintype.card_fin] at z
  have a : (RunLimit (⌈C*((n : ℝ)+1)^δ⌉₊+1) (BinaryLength n):ℝ) ≤
      crossingPrice b r (finer 4 d)*((n:ℝ)+1)^(δ+δ+δ) := by
    apply (run_bound p nn n).trans
    have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simp only [crossingPrice,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (log_price j) _) (by positivity)) (by positivity)
  apply (Nat.cast_le (α := ℝ)).mpr z |>.trans
  push_cast
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a 5)
      (by positivity)) (by positivity)).trans
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ (n:ℝ)+1),
    show (δ+δ+δ)*(↑(5:ℕ):ℝ) = tolerance d by
      unfold δ j; rw [finer_rate,finer_rate]; norm_num; ring]
  exact le_of_eq (by simp only [greedyPrice,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]; ring)

def scansPrice (r d : ℕ) :=
  1+4*(distancePrice b r d + distancePrice b (2*r) d + distancePrice b (3*r) d)

def nodePrice (r d : ℕ) := scansPrice b r d + greedyPrice b r d

theorem node_price (s : Simple G) (m : BudgetGraph b G) (S : Finset (Fin n)) :
    (rankNode G S r : ℝ) ≤ nodePrice b r d*((n:ℝ)+1)^tolerance d * (S.card:ℝ)^2 := by
  have p := (tolerance_range d).1
  have sub : BudgetGraph b (rankEdge G S) :=
    budget_subgraph b m (fun i => (rankNumbers S i).val) (Subtype.val_injective.comp
      (rankNumbers S).injective) (fun _ _ t => t)
  have good : Simple (rankEdge G S) := ⟨fun _ => s.1 _,fun _ _ => s.2 _ _⟩
  rw [rankNode,nodePrice,Nat.cast_add,Nat.cast_add,add_mul,add_mul]
  have le : S.card ≤ n := by simpa using card_le_univ S
  apply add_le_add
  · rcases S.eq_empty_or_nonempty with a|a
    · subst S; simp [rankAccess,tableAccess]
    have h := fun i => distance_price b i d good sub (rank_lists G S)
    have t := add_le_add (add_le_add (h r) (h (2*r))) (h (3*r))
    rw [← add_mul,← add_mul] at t
    unfold rankAccess
    simp only [scansPrice,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
    exact (add_le_add le_rfl t).trans (square_scale p (by positivity) le (card_pos.mpr a))
  apply (greedy_price b r d good sub (rank_lists G S)).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (add_le_add_left (Nat.cast_le.mpr le) 1) p.le)
      (by positivity)) (by positivity)

def preprocessPrice (r d : ℕ) := nodePrice b r (finer 1 d) * volumePrice b r (finer 1 d)

theorem preprocess_price (s : Simple G) (m : BudgetGraph b G) {W : ℕ → ℕ} {v : ℕ}
    (t : RankAccess s r (FreshRun G (3*r) univ) W v) :
    (v:ℝ) ≤ preprocessPrice b r d*((n:ℝ)+1)^(2+tolerance d) := by
  have u := volume_price b r (finer 1 d) s m (rank_mass t) 1
  rw [Fintype.card_fin,Nat.cast_one,show (1:ℝ)+1 = 2 by norm_num] at u
  apply (rank_sum (node_price b r (finer 1 d) s m) t).trans
  apply (mul_le_mul_of_nonneg_left u (by positivity)).trans
  rw [half_rate,preprocessPrice,Nat.cast_mul,show (2:ℝ)+tolerance d =
    tolerance d/2+(2+tolerance d/2) by ring,Real.rpow_add (by positivity) (tolerance d/2)]
  exact le_of_eq (by ring)

end SparseFO
