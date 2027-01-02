module
public import SparseFO.CoverComputation

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {n : ℕ} (E : Fin n → Fin n → Prop) (S : Finset (Fin n))

def localNumbers (S : Finset (Fin n)) : Fin S.card ≃ ↥S :=
  (Fintype.equivFinOfCardEq (show Fintype.card ↥S = S.card by simp)).symm

def localEdge (i j : Fin S.card) := E (localNumbers S i).val (localNumbers S j).val

def localLists : AdjLists S.card :=
  fun j => (List.finRange S.card).filter fun i => decide (localEdge E S i j)

theorem local_lists : ListsFor (localEdge E S) (localLists E S) :=
  ⟨fun _ => (List.nodup_finRange _).filter _,fun _ _ => by simp [localLists]⟩

/-- Inducing a graph by scanning the square and filling the three
distance tables used in covers, histories and intact clusters. -/
def inducedAccess (r : ℕ) :=
  let A := localLists E S
  S.card^2 + (tableAccess A r + tableAccess A (2*r) + tableAccess A (3*r))

variable {K : ∀ X : Type, (X → X → Prop) → Prop}

theorem square_scale {δ C : ℝ} (p : 0 < δ) (c : 0 ≤ C) {m n : ℕ} (b : m ≤ n)
    (h : 0 < m) :
    (m:ℝ)^2 + C*((m:ℝ)+1)^(2+δ) ≤
      (1+4*C)*((n:ℝ)+1)^δ * (m:ℝ)^2 := by
  have e : (1:ℝ) ≤ m := by exact_mod_cast h
  have t : (m:ℝ) ≤ n := by exact_mod_cast b
  have u : ((m:ℝ)+1)^δ ≤ ((n:ℝ)+1)^δ :=
    Real.rpow_le_rpow (by positivity) (by linarith) p.le
  have v := Real.one_le_rpow (show 1 ≤ (n:ℝ)+1 by simp) p.le
  have w : ((m:ℝ)+1)^2 ≤ 4*(m:ℝ)^2 := by nlinarith
  rw [Real.rpow_add (by positivity),Real.rpow_two]
  have g := mul_le_mul_of_nonneg_left (mul_le_mul w u (by positivity) (by positivity)) c
  nlinarith [mul_le_mul_of_nonneg_right v (sq_nonneg (m:ℝ))]

theorem induced_access (nd : NowhereDense K) (r : ℕ) {δ : ℝ} (p : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → Simple E →
      ∀ S, (inducedAccess E S r : ℝ) ≤ C*((n:ℝ)+1)^δ * (S.card:ℝ)^2 := by
  obtain ⟨C,_,c,_,h⟩ := cover_computation nd r p
  refine ⟨1+4*C,by positivity,?_⟩
  intro n E m s S
  rcases S.eq_empty_or_nonempty with a|a
  · subst S
    simp [inducedAccess,tableAccess]
  have sub : SubgraphFamily K _ (localEdge E S) :=
    ⟨_,_,⟨fun i => (localNumbers S i).val, Subtype.val_injective.comp
      (localNumbers S).injective⟩,m,fun _ _ t => t⟩
  have good : Simple (localEdge E S) := ⟨fun _ => s.1 _,fun _ _ => s.2 _ _⟩
  have t := (h _ _ _ sub good (local_lists E S)).1
  unfold inducedAccess
  push_cast
  exact (add_le_add le_rfl t).trans
    (square_scale p c (by simpa using card_le_univ S) (card_pos.mpr a))

end
end SparseFO
