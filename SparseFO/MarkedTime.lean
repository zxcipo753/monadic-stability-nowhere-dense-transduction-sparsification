module
public import SparseFO.MarkRecursion

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {P : Type} {Q i : ℕ} {u : Bool} {F : GTest P}

def ExactAnswers {n : ℕ} {E : Fin n → Fin n → Prop} (s : Simple E) (S : Finset (Fin n))
    (u : Bool) (F : GTest P) (p : MarkProgram n Q P) :=
  ∀ a : MarkInput n P, ∀ x : Fin n, (u = true → x ∈ S) →
    (runMarks p a x = true ↔ Full F (layer s S (fun j y => a j y = true)) (fun _ => x))

theorem marked_total (test : Budget (InputInk P) Q (AtSlot u i) F)
    (n : ℕ) {E : Fin n → Fin n → Prop} (s : Simple E) (S : Finset (Fin n)) :
    ∃ p : MarkProgram n Q P, FitsRows p S u ∧ ExactAnswers s S u F p := by
  have t := ordered_volume s (FreshRun E (3*Radius Q) S) S.card le_rfl
  let W := orderedVolume s (Radius Q) S.card (FreshRun E (3*Radius Q) S)
  have depth (j : ℕ) (D : DeletionRun E (3*Radius Q) j) : j ≤ 0+n := by
    simpa using Fintype.card_le_of_injective D.c (center_injective D)
  let b : MarkBoard Q 0 n := ⟨n,E,s,S,_,depth_limit s _ depth,W,t⟩
  obtain ⟨_,ok⟩ := scan_formula (resolve_all Q 0 n) test
  obtain ⟨p,g,_⟩ := ok b
  exact ⟨p,g.1,fun a => g.2 a (fun j y => a j y = true) (fun _ _ _ => Iff.rfl)⟩

variable {K : ∀ X : Type, (X → X → Prop) → Prop}

/-- The precomputed distance matrices are shared. W 1 counts their
entries and W 0 the array lengths, including intact clusters in both.
The evaluator itself only sees the installed program and the marks. -/
theorem marked_time (nd : NowhereDense K) (test : Budget (InputInk P) Q (AtSlot u i) F)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (E : Fin n → Fin n → Prop), K _ E → ∀ s : Simple E,
      ∃ (W : ℕ → ℕ) (p : MarkProgram n Q P),
        OrderedTree s (Radius Q) (FreshRun E (3*Radius Q) univ) W ∧
        FitsRows p univ u ∧ ExactAnswers s univ u F p ∧
        (W 1 : ℝ) ≤ C*((n:ℝ)+1)^(2+ε) ∧
        (arrayWork p n : ℝ) ≤ C*((n:ℝ)+1)^(1+ε) := by
  obtain ⟨h,lim⟩ := bounded_deletions nd (3*Radius Q)
  obtain ⟨D,d,vol⟩ := recursive_sizes nd (Radius Q) pos
  obtain ⟨c,build⟩ := scan_formula (resolve_all Q 0 h) test
  refine ⟨D+(c:ℝ)*(D+1),by positivity,?_⟩
  intro n E mem s
  have cap := (vol _ E mem s).2
  let W := orderedVolume s (Radius Q) n (FreshRun E (3*Radius Q) univ)
  have t := ordered_volume s (FreshRun E (3*Radius Q) univ) n (by simp)
  let b : MarkBoard Q 0 h := ⟨n,E,s,univ,_,depth_limit s _ (fun j r => by
    simpa using (lim _ E mem s j r).le),W,t⟩
  obtain ⟨p,g,w⟩ := build b
  refine ⟨W,p,t,g.1,fun a => g.2 a (fun j y => a j y = true) (fun _ _ _ => Iff.rfl),?_,?_⟩
  · have z := cap W (ordered_size t) 1
    rw [Fintype.card_fin,Nat.cast_one,show (1:ℝ)+1 = 2 by norm_num] at z
    exact z.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
  have z := cap W (ordered_size t) 0
  rw [Fintype.card_fin,Nat.cast_zero,zero_add] at z
  change arrayWork p (univ : Finset (Fin n)).card ≤ c*(W 0+1) at w
  rw [card_univ,Fintype.card_fin] at w
  have a : (arrayWork p n : ℝ) ≤ c*((W 0:ℝ)+1) := by exact_mod_cast w
  have m : (1:ℝ) ≤ ((n:ℝ)+1)^(1+ε) := Real.one_le_rpow (by simp) (by positivity)
  apply a.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left d) (by positivity))
  rw [mul_assoc,add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add z m) (by positivity)

end
end SparseFO
