module
public import SparseFO.BaseVisits

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} [Fintype (L 0)] [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    {K : Structures L} {k : ℕ} (c : SymbolIndex L)
    (fin : ∀ X D, K X D → Finite X) (low : HalfStable K)

variable {S : ℕ → SchemeData L} {cut m : ℕ} {g : LadderBook L}
    (good : ∀ X D, Gamma g X D → PassesAt S D cut)
    (sub : ∀ X D, PiecesOf K X D → Nonempty X → Gamma g X D)

omit [Fintype (L 0)] [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] [Fintype (PositiveSymbols L)]
    [Encodable (PositiveSymbols L)] in
theorem fits_arity (a : Fits L (k+2)) : ∀ n, L n → n ≤ k+3 := by
  rintro (_|n) r
  · exact Nat.zero_le _
  exact Nat.succ_le_succ (a n r)

abbrev childCard (S : ℕ → SchemeData L) (R : InputFamily L m) (i : Fin m) (j : ℕ) :=
  Nat.card (Option (oldVertices S R i j))

omit [Fintype (L 0)] [Encodable (Σ n, L n)] [Encodable (PositiveSymbols L)] in
include good sub in
theorem child_sizes {δ : ℝ} (p : 0 < δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m (R : InputFamily L m), K _ (inputFamily R) →
      ∀ (i : Fin m) (j : Fin (cut+2)), DecodedAt S cut (prefixReduct (extensionData R i)) j →
        (childCard S R i j:ℝ)+2 ≤ M*((m:ℝ)+2)^(1+δ) := by
  let _ : ∀ n, Finite (L n) := fun n => Finite.of_injective
    (fun u : L n => (⟨n,u⟩ : Σ n, L n)) (fun _ _ e => eq_of_heq (Sigma.mk.inj e).2)
  obtain ⟨C,c,t⟩ := scheduled_vertices good sub p
  refine ⟨C+2,by positivity,?_⟩
  intro m R mem i j read
  have u := t _ _ _ (smaller_piece (extension_data mem i)) read.1
  rw [Nat.card_fin] at u
  let Y := oldVertices S R i j
  let _ : Finite Y := finite_host _ _
  let _ := Fintype.ofFinite Y
  have e : childCard S R i j = Nat.card Y + 1 := by
    change Nat.card (Option Y) = _
    simp only [Nat.card_eq_fintype_card,Fintype.card_option]
  have l : (1:ℝ)+i.val ≤ (m:ℝ)+2 := by
    have z : (i.val:ℝ) < m := by exact_mod_cast i.isLt
    linarith
  rw [e,Nat.cast_add_one,add_mul]
  apply add_le_add
  · exact u.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) l (by positivity)) c)
  exact le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow
    (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity))

omit [Fintype (L 0)] [Encodable (Σ n, L n)] [Encodable (PositiveSymbols L)] in
include fin low good sub in
theorem visit_children (a : Fits L (k+2))
    (plan : VisitScheme (StepSymbol L (outputNames S cut)) k)
    (run : RunsWithin plan (PiecesOf (PrefixSteps S cut K))) {ε : ℝ} (pos : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ m (R : InputFamily L m), K _ (inputFamily R) →
      ∃ (u : Fin m → ℕ) (j : Fin m → Fin (cut+2)),
        (∀ i, DecodedAt S cut (prefixReduct (extensionData R i)) (j i) ∧
          visitTree plan (childInput S R i (j i)) (u i)) ∧
        ∀ i, (u i:ℝ) ≤ A*((m:ℝ)+2)^((k:ℝ)+3+ε) := by
  let _ : ∀ n, Finite (L n) := fun n => Finite.of_injective
    (fun u : L n => (⟨n,u⟩ : Σ n, L n)) (fun _ _ e => eq_of_heq (Sigma.mk.inj e).2)
  have bp : (1:ℝ) ≤ k+3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨d,h⟩ := inner_slack bp pos
  let δ := innerSlack (k+3) ε
  obtain ⟨M,g,size⟩ := child_sizes good sub d
  obtain ⟨D,y,t⟩ := run _ d
  have ext := (recursive_input (by omega) (fits_arity a) fin low (common_decoder good sub)).2.2.2
  refine ⟨D*M^((k:ℝ)+3+δ),by positivity,?_⟩
  intro m R mem
  choose j ok _uniq p using fun i => ext _ _ (extension_data mem i)
  have hit (i : Fin m) : PiecesOf (PrefixSteps S cut K) _
      (inputFamily (childInput S R i (j i))) := by
    let _ : Finite (oldVertices S R i (j i)) := finite_host _ _
    exact indexed_copy (p i)
  choose u r z using fun i => t _ _ (hit i)
  refine ⟨u,j,fun i => ⟨ok i,r i⟩,?_⟩
  intro i
  exact host_substitution g y d bp (h _ bp le_rfl)
    (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
    (size m R mem i (j i) (ok i)) (z i)

end
end SparseFO
