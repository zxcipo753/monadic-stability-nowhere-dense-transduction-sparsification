module
public import SparseFO.UniformScans

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {n : ℕ} (E : Fin n → Fin n → Prop) (S : Finset (Fin n))

/-- Number a live vertex by its rank in the ambient order.
Both directions can be tabulated by a left-to-right scan. -/
def rankNumbers (S : Finset (Fin n)) : Fin S.card ≃ ↥S :=
  (S.orderIsoOfFin rfl).toEquiv

def rankEdge (i j : Fin S.card) := E (rankNumbers S i).val (rankNumbers S j).val

def rankLists : AdjLists S.card :=
  fun j => (List.finRange S.card).filter fun i => decide (rankEdge E S i j)

theorem rank_lists : ListsFor (rankEdge E S) (rankLists E S) :=
  ⟨fun _ => (List.nodup_finRange _).filter _,fun _ _ => by simp [rankLists]⟩

/-- Inducing a graph by scanning the square and filling the three
distance tables used in covers, histories and intact clusters. -/
def rankAccess (r : ℕ) :=
  let A := rankLists E S
  S.card^2 + (tableAccess A r + tableAccess A (2*r) + tableAccess A (3*r))

variable {K : ∀ X : Type, (X → X → Prop) → Prop}

theorem rank_access (nd : NowhereDense K) (r : ℕ) {δ : ℝ} (p : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → Simple E →
      ∀ S, (rankAccess E S r : ℝ) ≤ C*((n:ℝ)+1)^δ * (S.card:ℝ)^2 := by
  obtain ⟨C,_,c,_,h⟩ := cover_computation nd r p
  refine ⟨1+4*C,by positivity,?_⟩
  intro n E m s S
  rcases S.eq_empty_or_nonempty with a|a
  · subst S
    simp [rankAccess,tableAccess]
  have sub : SubgraphFamily K _ (rankEdge E S) :=
    ⟨_,_,⟨fun i => (rankNumbers S i).val, Subtype.val_injective.comp
      (rankNumbers S).injective⟩,m,fun _ _ t => t⟩
  have good : Simple (rankEdge E S) := ⟨fun _ => s.1 _,fun _ _ => s.2 _ _⟩
  have t := (h _ _ _ sub good (rank_lists E S)).1
  unfold rankAccess
  push_cast
  exact (add_le_add le_rfl t).trans
    (square_scale p c (by simpa using card_le_univ S) (card_pos.mpr a))

def rankNode (E : Fin n → Fin n → Prop) (S : Finset (Fin n)) (r : ℕ) :=
  rankAccess E S r + orderAccess (rankLists E S) r

theorem rank_node (nd : NowhereDense K) (r : ℕ) {δ : ℝ} (p : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → Simple E →
      ∀ S, (rankNode E S r : ℝ) ≤ C*((n:ℝ)+1)^δ * (S.card:ℝ)^2 := by
  obtain ⟨A,a,h⟩ := rank_access nd r p
  obtain ⟨B,b,t⟩ := order_access nd r p
  refine ⟨A+B,by positivity,?_⟩
  intro n E mem s S
  have sub : SubgraphFamily K _ (rankEdge E S) :=
    ⟨_,_,⟨fun i => (rankNumbers S i).val, Subtype.val_injective.comp
      (rankNumbers S).injective⟩,mem,fun _ _ u => u⟩
  have good : Simple (rankEdge E S) := ⟨fun _ => s.1 _,fun _ _ => s.2 _ _⟩
  rw [rankNode,Nat.cast_add,add_mul,add_mul]
  apply add_le_add (h _ E mem s S)
  apply (t _ _ _ sub good (rank_lists E S)).trans
  have le : S.card ≤ n := by simpa using card_le_univ S
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (add_le_add_left (Nat.cast_le.mpr le) 1) p.le) b)
      (by positivity)

end
end SparseFO
