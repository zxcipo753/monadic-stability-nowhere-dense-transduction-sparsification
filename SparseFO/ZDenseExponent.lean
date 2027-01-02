module
public import SparseFO.ZPrefixSlices

@[expose] public section
open Finset
namespace SparseFO
noncomputable section

/-- Numeric part of the prefix recurrence, indexed by the arity excess over two. -/
def prefixExponent : ℕ → ℕ
  | 0 => 3
  | k+1 => max 3 (max (k+3) (1+prefixExponent k))

theorem prefix_exponent (k : ℕ) : prefixExponent k = k+3 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [prefixExponent,ih]; omega

theorem dense_scale (n a l : ℕ) (len : n^a ≤ l) :
    ((n:ℝ)+2)^a ≤ 3^a*((l:ℝ)+2) := by
  rcases Nat.eq_zero_or_pos n with h|h
  · subst n; simp only [Nat.cast_zero,zero_add]
    apply le_trans (pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ 3 by norm_num) a)
    exact le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) l])
  have e : (1:ℝ) ≤ n := by exact_mod_cast h
  have b : (n:ℝ)^a ≤ l := by exact_mod_cast len
  apply le_trans (pow_le_pow_left₀ (by positivity) (show (n:ℝ)+2 ≤ 3*n by linarith) a)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The length conversion does not apply to an arbitrary list or to an
upper bound on arity when no relation of that arity is present. -/
theorem dense_conversion {a n l : ℕ} (ha : 0 < a) (len : n^a ≤ l)
    {ε C t : ℝ} (eps : 0 < ε) (c : 0 ≤ C)
    (h : t ≤ C*((n:ℝ)+2)^((a:ℝ)+1+a*ε)) :
    t ≤ C*((3:ℝ)^a)^((1:ℝ)+1/a+ε)*((l:ℝ)+2)^((1:ℝ)+1/a+ε) := by
  have ap : (0:ℝ) < a := by exact_mod_cast ha
  let z : ℝ := 1+1/(a:ℝ)+ε
  have p : 0 ≤ z := by unfold z; positivity
  have e : (a:ℝ)+1+a*ε = a*z := by unfold z; field_simp
  rw [e,Real.rpow_mul (by positivity),Real.rpow_natCast] at h
  have u := Real.rpow_le_rpow (by positivity) (dense_scale n a l len) p
  rw [Real.mul_rpow (by positivity) (by positivity)] at u
  exact h.trans ((mul_le_mul_of_nonneg_left u c).trans (le_of_eq (mul_assoc _ _ _).symm))

variable {L : ℕ → Type} {K : Structures L} [Encodable (Σ n, L n)] [Fintype (PositiveSymbols L)]
    [Encodable (PositiveSymbols L)] [Fintype (SymbolSet L)] (c : SymbolIndex L) {w : ℕ} (a : Fits L w)

/-- This is the actual radix order of the input stream, not the order
obtained by sorting arbitrary codes for functions into the domain. -/
theorem streamed_growth (fin : ∀ X D, K X D → Finite X) (low : HalfStable K)
    {ε : ℝ} (eps : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (m : ℕ) (x : Fin m) (R : InputFamily L m), K _ (inputFamily R) →
      let t := loadInput c x (sendInput R)
      let G := UniversalSchedule a (codeIndex c a x (sendInput R))
      ∀ s, (Finset.card s : ℝ) + EdgeNumber ((portHost G c t x).binary ()) s ≤
        C * ((m:ℝ)+2)^(1+ε) := by
  obtain ⟨h,sub⟩ := stable_envelope (half_to_bounds fin low)
  have all := cutoff_valid c h a
  let _ : ∀ n, Countable (L n) := fun n =>
    Function.Injective.countable (f := fun z : L n => (⟨n,z⟩ : Σ n, L n)) (by
      intro i j e; cases e; rfl)
  obtain ⟨C,nn,b⟩ := selected_growth all (fun _ _ t u => sub _ _ u t) eps
  refine ⟨C+1,by linarith,?_⟩
  intro m x R mem t G
  let H := tapeTable t x
  have eq : SuppliedData c H = inputFamily R := load_correct c x R
  have sel : Selected (UniversalSchedule a) (SuppliedData c H) (codeIndex c a x (sendInput R)+1) :=
    .inr ⟨⟨x⟩,_,by rw [eq]; exact code_index c a x R,rfl⟩
  have g := b _ _ _ (eq.symm ▸ mem) sel _ _ (graph_simple _)
    (generated_embedding c H (generatedLayout G) (rowsRadix G m))
  have u := g.2
  rw [Nat.card_fin] at u
  unfold portHost storedTable rowArray
  rw [tape_matrix]
  intro s
  exact (u s).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end
end SparseFO
