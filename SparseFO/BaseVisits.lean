module
public import SparseFO.VisitScheme

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} [Fintype (L 0)] [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    {K : Structures L} {k : ℕ} (c : SymbolIndex L)
    (fin : ∀ X D, K X D → Finite X) (low : HalfStable K)

omit [Fintype (L 0)] [Encodable (Σ n, L n)] [Fintype (PositiveSymbols L)]
    [Encodable (PositiveSymbols L)] in
theorem dense_visit_bound (a : Fits L (k+1)) (m : ℕ) {δ : ℝ} (p : 0 < δ) :
    (denseEntries L m:ℝ) ≤ Fintype.card (SymbolSet L)*((m:ℝ)+2)^((k:ℝ)+2+δ) := by
  apply (Nat.cast_le (α := ℝ) |>.mpr (dense_entries a m)).trans
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,← Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by push_cast; linarith)) (by positivity)

include fin low in
theorem all_prefix_rows (a : Fits L (k+1)) {δ : ℝ} (d : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m (R : InputFamily L m), K _ (inputFamily R) →
    ∃ v, prefixRows c a R v ∧ ∀ i, (v i:ℝ) ≤ C*((m:ℝ)+2)^((k:ℝ)+2+δ) := by
  obtain ⟨C,p,t⟩ := prefix_visit_bound c a fin low d
  refine ⟨C,p,?_⟩
  intro m R mem
  choose v h b using fun i : Fin m =>
    t (i.val+1) 0 (restrictionInput R i) (restriction_input mem i)
  refine ⟨v,h,fun i => (b i).trans (mul_le_mul_of_nonneg_left ?_ p)⟩
  have e : ((i.val+1:ℕ):ℝ) ≤ m := by exact_mod_cast i.isLt
  apply (Real.rpow_le_rpow (by positivity) (add_le_add_left e 2) (by positivity : 0 ≤ 2+δ)).trans
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) m])
    (by linarith [Nat.cast_nonneg (α := ℝ) k])

include fin low in
theorem binary_visits (a : Fits L 1) :
    RunsWithin (VisitScheme.base c a) K := by
  intro ε pos
  obtain ⟨C,p,t⟩ := all_prefix_rows (k := 0) c fin low a pos
  refine ⟨(Fintype.card (SymbolSet L):ℝ)+C,by positivity,?_⟩
  intro m R mem
  obtain ⟨v,h,b⟩ := t m R mem
  refine ⟨denseEntries L m + ∑ i, v i,?_,?_⟩
  · rw [visitTree]
    exact ⟨v,h,rfl⟩
  rw [Nat.cast_add,Nat.cast_sum,show (↑(0:ℕ):ℝ)+3+ε = (↑(0:ℕ):ℝ)+2+ε+1 by ring]
  exact charge_prefixes (by positivity) p (dense_visit_bound (k := 0) a m pos) b

end
end SparseFO
