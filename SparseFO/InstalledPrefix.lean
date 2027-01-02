module
public import SparseFO.PrefixTranscript
public import SparseFO.IntervalSchedule

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
theorem responds_raise {L : ℕ → Type} {P I : Type} {m : ℕ} {D : StructureOn L (Fin m)}
    {p : I → RealFO L P Empty} {r : I → Channel P m} {A B : ℝ}
    (h : Responds D p r A) (t : A ≤ B) : Responds D p r B :=
  fun i M => ⟨(h i M).1,(h i M).2.trans t⟩

variable {L : ℕ → Type} [Fintype (L 0)] [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    {K : Structures L} {w : ℕ} (c : SymbolIndex L) (a : Fits L w)
    (fin : ∀ X D, K X D → Finite X) (low : HalfStable K)

include a fin low in
theorem install_prefix (S : ℕ → SchemeData L) (i : ℕ) [SchemeWiring (S i)]
    {δ : ℝ} (d : 0 < δ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ m (x : Fin m) (s : InputTape m),
      PiecesOf K _ (tapeModel c s x) → FirstPass S (tapeModel c s x) i →
      ∃ v, RealizedPrefix S i c s x v ∧
        (v:ℝ) ≤ A*((m:ℝ)+2)^(2+δ) + queryCount (S i) c s x i * (B*((m:ℝ)+2)^(1+δ)) := by
  let _ : ∀ n, Finite (L n) := fun n => Finite.of_injective
    (fun u : L n => (⟨n,u⟩ : Σ n, L n)) (fun _ _ e => eq_of_heq (Sigma.mk.inj e).2)
  obtain ⟨A,B,y,z,h⟩ := family_calls a fin low (testQuestions S i) d
  obtain ⟨C,D,j,k,t⟩ := family_calls a fin low (rowQuestions (S i)) d
  refine ⟨A+C,B+D,by positivity,by positivity,?_⟩
  intro m x s mem f
  obtain ⟨u,p,e,o,r⟩ := h m x _ mem
  obtain ⟨v,q,g,l,w⟩ := t m x _ mem
  have b : B*((m:ℝ)+2)^(1+δ) ≤ (B+D)*((m:ℝ)+2)^(1+δ) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right k) (by positivity)
  have y' : D*((m:ℝ)+2)^(1+δ) ≤ (B+D)*((m:ℝ)+2)^(1+δ) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left z) (by positivity)
  obtain ⟨n,z',bound⟩ := realized_prefix S i c s x f e g (responds_raise r b) (responds_raise w y')
  rw [add_mul A C]
  exact ⟨n,z',bound.trans (add_le_add (add_le_add o l) le_rfl)⟩

theorem combine_prefix_price {v m q : ℕ} {A B C δ : ℝ}
    (a : 0 ≤ A) (b : 0 ≤ B) (pos : 0 < δ)
    (count : (q:ℝ) ≤ C*((m:ℝ)+2)^(1+δ))
    (h : (v:ℝ) ≤ A*((m:ℝ)+2)^(2+δ) + q * (B*((m:ℝ)+2)^(1+δ))) :
    (v:ℝ) ≤ (A+C*B)*((m:ℝ)+2)^(2+(δ+δ)) := by
  rw [add_mul]
  apply h.trans
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by linarith)) a
  apply (mul_le_mul_of_nonneg_right count (show 0 ≤ B*((m:ℝ)+2)^(1+δ) by positivity)).trans
  rw [show (2:ℝ)+(δ+δ) = 1+δ+(1+δ) by ring,Real.rpow_add (by positivity) (1+δ) (1+δ)]
  exact le_of_eq (by ring)

end
end SparseFO
