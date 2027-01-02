module
public import SparseFO.LinkedInputs

@[expose] public section
open Function Finset
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} [Fintype (L 0)] [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    {k : ℕ} (c : SymbolIndex L)

include c in
theorem arity_tables {K : Structures L} (fin : ∀ X D, K X D → Finite X) (low : HalfStable K)
    (a : Fits L (k+2)) :
    ∃ (cut : ℕ) (plan : VisitScheme (StepSymbol L (outputNames (UniversalSchedule a) cut)) k),
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ m (R : InputFamily L (m+1)), K _ (inputFamily R) →
      ∃ b, LinkedInputs c a cut plan R b ∧ (b:ℝ) ≤ C*((m:ℝ)+3)^((k:ℝ)+4+ε) := by
  let _ : ∀ n, Finite (L n) := fun n => Finite.of_injective
    (fun u : L n => (⟨n,u⟩ : Σ n, L n)) (fun _ _ e => eq_of_heq (Sigma.mk.inj e).2)
  obtain ⟨g,h⟩ := stable_envelope (pieces_stable fin (half_to_bounds fin low))
  obtain ⟨cut,good⟩ := scheduled_description a g
  have sub := fun X D (j : PiecesOf K X D) (p : Nonempty X) => h X D p j
  let S := UniversalSchedule a
  let T := StepSymbol L (outputNames S cut)
  let J := PrefixSteps S cut K
  obtain ⟨arity,size,stable,_⟩ := recursive_input (by omega) (fits_arity a) fin low
    (common_decoder good sub)
  have small : Fits T (k+1) := by
    intro n r
    have z := arity (n+1) r
    omega
  let _ : Finite (Σ n, T n) := size
  let _ : Finite (T 0) := Finite.of_injective
    (fun r : T 0 => (⟨0,r⟩ : Σ n, T n)) (fun _ _ e => eq_of_heq (Sigma.mk.inj e).2)
  let _ := finite_positive T
  let _ := Fintype.ofFinite (T 0)
  let _ := Fintype.ofFinite (SymbolSet T)
  let _ := Fintype.ofFinite (PositiveSymbols T)
  let _ := Encodable.ofCountable (Σ n, T n)
  let _ := Encodable.ofCountable (PositiveSymbols T)
  let c' : SymbolIndex T := ⟨Encodable.encode,Encodable.encode_injective⟩
  have f : ∀ X D, J X D → Finite X := prefix_steps_finite
  have lo := bounds_to_half (pieces_stable f (half_to_bounds f stable))
  obtain ⟨plan,b⟩ := arity_visits c' (pieces_finite f) lo small
  exact ⟨cut,plan,fun _ d => linked_bound c a cut plan (extend_visits c fin low a good sub plan b) d⟩

end
end SparseFO
