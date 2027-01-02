module
public import SparseFO.GeneralDiscovery

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} {P : Type} {K : Structures L} {S : ℕ → SchemeData L}
    {k w : ℕ} [Fintype (PositiveSymbols L)] [∀ n, Countable (L n)]
    [Finite (L 0)] [Finite (Σ n, L n)] {h : LadderBook L}

variable [Encodable (Σ n, L n)] [Encodable (PositiveSymbols L)]

theorem general_calls (a : Fits L w)
    (fin : ∀ X D, K X D → Finite X) (low : HalfStable K)
    (f : RealFO L P Empty) {ε : ℝ} (pos : 0 < ε) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ (Z X : Type) [Finite X] (_e : Z ≃ Option X) (D : StructureOn L Z), PiecesOf K Z D →
      EmittedCalls D f (A*(1+Nat.card X:ℝ)^(2+ε)) (B*(1+Nat.card X:ℝ)^(1+ε)) := by
  have ar : ∀ n, L n → n ≤ max 3 (w+1) := by
    rintro (_|n) r
    · exact Nat.zero_le _
    exact (Nat.succ_le_succ (a n r)).trans (le_max_right _ _)
  have big : 3 ≤ max 3 (w+1) := le_max_left _ _
  obtain ⟨g,sub⟩ := stable_envelope (pieces_stable fin (half_to_bounds fin low))
  obtain ⟨k,ok⟩ := scheduled_description a g
  obtain ⟨A,B,c,d,t⟩ := nested_calls big ar fin low ok (fun _ _ u v => sub _ _ v u) f pos
  exact ⟨A,B,c,d,t⟩

theorem nonempty_calls (a : Fits L w) (fin : ∀ X D, K X D → Finite X) (low : HalfStable K)
    (f : RealFO L P Empty) {ε : ℝ} (pos : 0 < ε) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ m (_x : Fin m) (D : StructureOn L (Fin m)), PiecesOf K _ D →
      EmittedCalls D f (A*((m:ℝ)+2)^(2+ε)) (B*((m:ℝ)+2)^(1+ε)) := by
  obtain ⟨A,B,c,d,t⟩ := general_calls a fin low f pos
  refine ⟨A,B,c,d,?_⟩
  rintro (_|m) x D mem
  · exact x.elim0
  have e := t _ _ (finSuccEquiv m) D mem
  rw [Nat.card_fin] at e
  apply raise_calls e
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (by push_cast; linarith) (by positivity)) c
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (by push_cast; linarith) (by positivity)) d

end
end SparseFO
