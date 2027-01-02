module
public import SparseFO.QueryBatches

@[expose] public section
open Function Finset
namespace SparseFO
noncomputable section

theorem sum_batch_time {C D M N n q a b δ η : ℝ} (c : 0 ≤ C) (d : 0 ≤ D) (m : 0 ≤ M)
    (one : 1 ≤ N) (t : 0 ≤ n) (e : 0 < η) (eq : δ = innerSlack 2 η)
    (size : n ≤ M*N^(1+δ)) (many : q ≤ C*N^(1+η))
    (pre : a ≤ D*n^(2+δ)) (scan : b ≤ q*(D*n^(1+δ))) :
    a+b ≤ (D*M^(2+δ)+C*(D*M^(1+δ))) * N^(2+(η+η)) := by
  subst δ
  obtain ⟨p,r⟩ := inner_slack (by norm_num : (1:ℝ) ≤ 2) e
  have v := host_substitution m d p (by norm_num) (r 2 (by norm_num) le_rfl) one t size pre
  have w := host_substitution m d p le_rfl (r 1 le_rfl (by norm_num)) one t size le_rfl
  have nn := zero_le_one.trans one
  rw [add_mul]
  apply add_le_add
  · exact v.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le one (by linarith)) (by positivity))
  have u := scan.trans (mul_le_mul many w (by positivity) (by positivity))
  rw [show (2:ℝ)+(η+η) = 1+η+(1+η) by ring,Real.rpow_add (by positivity) (1+η) (1+η)]
  exact u.trans (le_of_eq (by ring))

variable {L : ℕ → Type} [Fintype (L 0)] [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    {I P : Type} [Fintype I] {w : ℕ} {K : Structures L}
    {J : ∀ X : Type, (X → X → Prop) → Prop}

/-- This bounds the total distance accesses and evaluation work for
any transcript meeting the representative search budget on a host
of the stated size. It does not construct that intermediate host. -/
theorem prefix_batches (c : SymbolIndex L) (a : Fits L w)
    (fin : ∀ X D, K X D → Finite X) (low : HalfStable K) (nd : NowhereDense J)
    (p : I → GraphQuestion P 0) {ε M : ℝ} (pos : 0 < ε) (size : 0 ≤ M) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ m (x : Fin m) (R : InputFamily L m), K _ (inputFamily R) →
      ∀ (n : ℕ) (E : Fin n → Fin n → Prop), J _ E →
      (n:ℝ)+1 ≤ M*((m:ℝ)+2)^(1+innerSlack 2 (ε/2)) → ∀ s : Simple E,
      ∃ b : ∀ i, AnswerProgram s (p i), ∀ l : List (I × MarkInput n P),
        l.length ≤ prefixQueries c a x R →
        ((batchLoads p b:ℝ) + batchScans p b l ≤ A*((m:ℝ)+2)^(2+ε)) ∧
          ∀ t ∈ l, replyTo p b t = true ↔ Sat (assignment E t.2) (p t.1) Fin.elim0 := by
  let δ := innerSlack 2 (ε/2)
  have u := half_pos pos
  obtain ⟨C,d,r⟩ := interval_schedule c a fin low u
  obtain ⟨D,h,t⟩ := query_batches p nd (inner_slack (by norm_num : (1:ℝ) ≤ 2) u).1
  refine ⟨D*M^(2+δ)+C*(D*M^(1+δ)),by positivity,?_⟩
  intro m x R mem n E z v s
  obtain ⟨b,k,y⟩ := t n E z s
  refine ⟨b,fun l g => ⟨?_,(y l).2⟩⟩
  have o := sum_batch_time d h size (by linarith [Nat.cast_nonneg (α := ℝ) m])
    (by positivity) u rfl v
    ((Nat.cast_le.mpr g).trans (r m x R mem)) k (y l).1
  rw [add_halves] at o
  exact o

end
end SparseFO
