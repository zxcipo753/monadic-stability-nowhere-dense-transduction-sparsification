module
public import SparseFO.ScheduledSize
public import SparseFO.BallTraces

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} {K : Structures L} [Fintype (PositiveSymbols L)]
  [∀ n, Countable (L n)] {S : ℕ → SchemeData L}
  {h : LadderBook L} {k : ℕ} (u : ∀ X D, Gamma h X D → PassesAt S D k)
  (m : ∀ X D, K X D → Nonempty X → Gamma h X D)

theorem combine_growth {C D n x y δ ε : ℝ} (c : 0 ≤ C) (d : 0 ≤ D) (p : 0 < δ)
    (q : (1+δ)*(1+δ) ≤ 1+ε) (a : 1 ≤ n) (b : 0 ≤ x)
    (v : x ≤ C * n^(1+δ)) (e : y ≤ D * x^(1+δ)) :
    y ≤ D * C^(1+δ) * n^(1+ε) := by
  have nn := zero_le_one.trans a
  refine e.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow b v (by positivity)) d).trans ?_)
  rw [Real.mul_rpow c (by positivity),← Real.rpow_mul nn,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le a q) (by positivity)

def EmbeddedOutput {X Y : Type} (G : X → X → Prop) (E : Y → Y → Prop) :=
  ∃ f : X ↪ Y, ∀ x y, G x y → E (f x) (f y)

include u m in
theorem selected_growth {ε : ℝ} (eps : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : Type) [Finite W] (D : StructureOn L W) (i : ℕ),
      K W D → Selected S D i →
      ∀ (Y : Type) (G : Y → Y → Prop), Simple G →
      EmbeddedOutput G ((BuiltHost (WithEmpty S i).desc D).binary ()) →
      Finite Y ∧ ∀ s : Finset Y, (s.card : ℝ) + EdgeNumber G s ≤
        C * (Nat.card W + 2 : ℝ)^(1+ε) := by
  let δ := min (ε/3) 1
  have pos : 0 < δ := lt_min (by positivity) zero_lt_one
  have exp : (1+δ)*(1+δ) ≤ 1+ε := by
    have v : δ ≤ 1 := min_le_right _ _
    have t : δ ≤ ε/3 := min_le_left _ _
    nlinarith
  obtain ⟨C,c,b⟩ := scheduled_vertices u m pos
  obtain ⟨A,a,g⟩ := sparse_total (subgraph_sparse (direct_sparse u m)) pos
  refine ⟨A*C^(1+δ),by positivity,?_⟩
  rintro W _ D i mem sel Y G simple ⟨f,edge⟩
  let _ := finite_host (WithEmpty S i).desc D
  let fin := Finite.of_injective f f.injective
  refine ⟨fin,?_⟩
  intro s
  have sub : SubgraphFamily (ScheduledHosts S K) Y G :=
    ⟨_,_,f,⟨W,inferInstance,D,i,mem,sel,rfl⟩,edge⟩
  apply combine_growth c a pos exp (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.card W)])
    (by positivity) _ (g Y G s sub simple)
  have le : s.card ≤ Nat.card (SchemeVertex (WithEmpty S i) D) := by
    let _ := Fintype.ofFinite Y
    exact (show s.card ≤ Nat.card Y by rw [Nat.card_eq_fintype_card]; exact card_le_univ s).trans
      (Nat.card_le_card_of_injective f f.injective)
  refine (add_le_add (Nat.cast_le.mpr le) le_rfl).trans ((b W D i mem sel).trans ?_)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)) c

end
end SparseFO
