module
public import SparseFO.PortSize
public import SparseFO.DirectHosts
public import SparseFO.EdgeGrowth

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} {K : Structures L} [Fintype (PositiveSymbols L)]
  [∀ n, Countable (L n)] {S : ℕ → SchemeData L}
  {h : LadderBook L} {k : ℕ} (u : ∀ X D, Gamma h X D → PassesAt S D k)
  (m : ∀ X D, K X D → Nonempty X → Gamma h X D)

include u m in
theorem scheduled_vertices {ε : ℝ} (eps : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : Type) [Finite W] (D : StructureOn L W) (i : ℕ),
      K W D → Selected S D i →
      (Nat.card (SchemeVertex (WithEmpty S i) D) : ℝ) + 1 ≤
        C * (1 + Nat.card W : ℝ)^(1+ε) := by
  choose c nn b using fun i : Fin (k+2) =>
    port_growth (WithEmpty S i).desc (gamma_bounds h) eps
  refine ⟨∑ i, c i,sum_nonneg fun i _ => nn i,?_⟩
  intro W _ D i mem sel
  have le : i < k+2 ∧ (Subsingleton W ∨
      (Gamma h W D ∧ Interp D (SortCheck (WithEmpty S i).desc) Empty.elim)) := by
    rcases sel with ⟨e,rfl⟩|⟨ne,j,p,rfl⟩
    · exact ⟨by omega,.inl inferInstance⟩
    have t := m W D mem ne
    have l := p.2 k (u W D t)
    exact ⟨by omega,.inr ⟨t,p.1.1⟩⟩
  exact (b ⟨i,le.1⟩ _ D le.2).trans (mul_le_mul_of_nonneg_right
    (single_le_sum (f := c) (fun j _ => nn j) (mem_univ _)) (by positivity))

theorem sparse_total {H : ∀ W : Type, (W → W → Prop) → Prop} (nd : NowhereDense H)
    {ε : ℝ} (eps : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : Type) (G : W → W → Prop) (s : Finset W), H W G → Simple G →
      (s.card : ℝ) + EdgeNumber G s ≤ C * ((s.card : ℝ)+1)^(1+ε) := by
  obtain ⟨N,b⟩ := almost_linear_edges nd eps
  refine ⟨(N:ℝ)^2+2,by positivity,?_⟩
  intro W G s mem simple
  have lt : (s.card:ℝ)+1 ≤ ((s.card : ℝ)+1)^(1+ε) :=
    Real.self_le_rpow_of_one_le (by simp) (by linarith)
  by_cases le : N ≤ s.card
  · have t := (b W G s mem simple le).trans_le (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num)) (by positivity))
    nlinarith [mul_nonneg (sq_nonneg (N:ℝ)) (show (0:ℝ) ≤ ((s.card:ℝ)+1)^(1+ε) by positivity)]
  have q : EdgeNumber G s ≤ N^2 := by
    unfold EdgeNumber IncCount
    refine (Nat.div_le_self _ _).trans ((sum_le_sum (fun x (_ : x ∈ s) =>
      card_filter_le s (G x))).trans ?_)
    rw [sum_const,smul_eq_mul,sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have t : (EdgeNumber G s : ℝ) ≤ (N:ℝ)^2 := by exact_mod_cast q
  nlinarith [le_mul_of_one_le_right (sq_nonneg (N:ℝ))
    (Real.one_le_rpow (show 1 ≤ (s.card:ℝ)+1 by simp) (show 0 ≤ 1+ε by positivity))]

end
end SparseFO
