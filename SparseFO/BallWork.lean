module
public import SparseFO.PathSupport
public import SparseFO.EdgeGrowth

@[expose] public section
open Function Finset
namespace SparseFO
variable {n : ℕ} {G : Fin n → Fin n → Prop} {A : AdjLists n}

def allEntries (A : AdjLists n) := ∑ y, (A y).length

theorem listed_entries (s : Simple G) (h : ListsFor G A) :
    allEntries A = IncCount G univ univ := by
  classical
  unfold allEntries IncCount
  apply sum_congr rfl
  intro i _
  rw [← List.toFinset_card_of_nodup (h.nodup i)]
  apply congrArg Finset.card
  ext j
  simp only [List.mem_toFinset,h.exactAt,mem_filter,mem_univ,true_and]
  exact ⟨s.2 j i,s.2 i j⟩

theorem entries_square (A : AdjLists n) (h : ListsFor G A) : allEntries A ≤ n*n := by
  have small (i) : (A i).length ≤ n := by
    simpa using List.Nodup.length_le_card (h.nodup i)
  simpa [allEntries] using sum_le_sum (s := univ) (fun i _ => small i)

variable {K : ∀ X : Type, (X → X → Prop) → Prop}

theorem sparse_entries (nd : NowhereDense K) {ε : ℝ} (p : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (G : Fin n → Fin n → Prop) (A : AdjLists n),
      SubgraphFamily K _ G → Simple G → ListsFor G A →
      (allEntries A : ℝ) ≤ C * ((n:ℝ)+1)^(1+ε) := by
  obtain ⟨N,b⟩ := almost_linear_edges (subgraph_sparse nd) p
  refine ⟨(N:ℝ)^2+3,by positivity,?_⟩
  intro n G A mem s h
  have u : (1:ℝ) ≤ ((n:ℝ)+1)^(1+ε) := Real.one_le_rpow (by simp) (by positivity)
  by_cases le : N ≤ n
  · have t := b _ G univ mem s (by simpa using le)
    rw [card_univ,Fintype.card_fin] at t
    have d : allEntries A ≤ 2*EdgeNumber G univ+1 := by
      rw [listed_entries s h,EdgeNumber]
      omega
    have a : (allEntries A : ℝ) ≤ 2*(EdgeNumber G univ : ℝ)+1 := by exact_mod_cast d
    have q := t.trans_le (Real.rpow_le_rpow (Nat.cast_nonneg _) (le_add_of_nonneg_right
      (show (0:ℝ) ≤ 1 by norm_num)) (by positivity))
    nlinarith [mul_nonneg (sq_nonneg (N:ℝ)) (zero_le_one.trans u)]
  have sm : allEntries A ≤ N^2 := by
    rw [sq]
    exact (entries_square A h).trans (Nat.mul_le_mul (by omega) (by omega))
  have : (allEntries A : ℝ) ≤ (N:ℝ)^2 := by exact_mod_cast sm
  exact this.trans ((le_add_of_nonneg_right (by norm_num)).trans
    (le_mul_of_one_le_right (by positivity) u))

/-- Reservations include the initial vector, the old and new cell per
pass and the entire incoming list even when a predecessor is found early. -/
def rowAccess (A : AdjLists n) (r : ℕ) := n + r*(2*n+allEntries A)
def tableAccess (A : AdjLists n) (r : ℕ) := n * rowAccess A r

theorem distance_access (nd : NowhereDense K) (r : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (G : Fin n → Fin n → Prop) (A : AdjLists n),
      SubgraphFamily K _ G → Simple G → ListsFor G A →
      (rowAccess A r : ℝ) ≤ C * ((n:ℝ)+1)^(1+ε) ∧
      (tableAccess A r : ℝ) ≤ C * ((n:ℝ)+1)^(2+ε) := by
  obtain ⟨C,u,b⟩ := sparse_entries nd p
  refine ⟨1+(r:ℝ)*(2+C),by positivity,?_⟩
  intro n G A mem s h
  let t := (n:ℝ)+1
  have a : (n:ℝ) ≤ t^(1+ε) := by
    refine le_trans (show (n:ℝ) ≤ t by unfold t; linarith) ?_
    exact Real.self_le_rpow_of_one_le (by unfold t; simp) (by linarith)
  have f : (rowAccess A r : ℝ) ≤ (1+(r:ℝ)*(2+C))*t^(1+ε) := by
    have w : (allEntries A : ℝ) ≤ C*t^(1+ε) := b n G A mem s h
    simp only [rowAccess,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    nlinarith [mul_le_mul_of_nonneg_left (show 2*(n:ℝ)+allEntries A ≤
      (2+C)*t^(1+ε) by linarith) (Nat.cast_nonneg r)]
  refine ⟨f,?_⟩
  rw [tableAccess,Nat.cast_mul,show (2:ℝ)+ε = 1+(1+ε) by ring,Real.rpow_add (by positivity),
    Real.rpow_one]
  rw [mul_left_comm]
  exact mul_le_mul (by linarith) f (by positivity) (by positivity)

end SparseFO
