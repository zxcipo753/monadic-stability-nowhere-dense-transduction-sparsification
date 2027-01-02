module
public import SparseFO.ZChildTests

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {P : Type} {G : Canvas P} {C : G.X → Prop} {D : Finset G.X}
    {ρ : ℕ → Option G.X} {q z : ℕ} {U : Finset ℕ} {M : Ink P → Prop} {F : GTest P}

/-- A free variable mapped to `some v` is specialized, including when
v is a deleted answer at the outermost call. -/
theorem restore_update {X : Type} (ρ : ℕ → Option X) (a : ℕ → X) (i : ℕ) (v : Option X) (x : X) :
    restore (update ρ i v) (update a i x) = update (restore ρ a) i (v.getD x) := by
  funext j
  by_cases h : j = i
  · simp [h,restore]
  simp [restore,update_of_ne h]

theorem child_quantifier (fresh : z ∉ U)
    (b : ∀ σ, ChildTest G C D q (freeAfter σ (insert z U))
      (fun a => F G C (restore σ a))) :
    ChildTest G C D (q+1) (freeAfter ρ U) (fun a => Quantify z F G C (restore ρ a)) := by
  have live : freeAfter (update ρ z none) (insert z U) = insert z (freeAfter ρ U) := by
    ext j; by_cases e : j = z <;> simp [freeAfter,e]
  have fixed (x : G.X) : freeAfter (update ρ z (some x)) (insert z U) = freeAfter ρ U := by
    ext j; by_cases e : j = z <;> simp [freeAfter,e,fresh]
  have t := b (update ρ z none)
  rw [live] at t
  obtain ⟨T,h,k⟩ := t
  have remain : ChildTest G C D (q+1) (freeAfter ρ U) (fun a =>
      ∃ x, (C x ∧ x ∉ D) ∧ F G C (update (restore ρ a) z x)) := by
    refine ⟨_,.ex (fun e => fresh (mem_filter.mp e).1) h,fun a => ?_⟩
    apply exists_congr; intro x
    apply and_congr_right; intro _
    have e := k (update a z x)
    exact e.trans (iff_of_eq (congrArg (F G C) (restore_update ρ a z none x)))
  have deleted (x : ↥D) : ChildTest G C D (q+1) (freeAfter ρ U) (fun a =>
      C x ∧ F G C (update (restore ρ a) z x.val)) := by
    have u := b (update ρ z (some x.val))
    rw [fixed] at u
    obtain ⟨S,g,e⟩ := u
    refine child_and (child_constant (C x)) ⟨S,budget_raise g (fun _ => id) (Nat.le_succ _),?_⟩
    intro a
    have j := restore_update ρ a z (some x.val) (a z)
    have u : update a z (a z) = a := by funext i; by_cases h : i = z <;> simp [h]
    exact (e a).trans (iff_of_eq (congrArg (F G C)
      ((congrArg (restore (update ρ z (some x.val))) u.symm).trans j)))
  exact child_congr (child_or remain (child_some deleted)) (fun a => (live_choices C D
    (fun x => F G C (update (restore ρ a) z x))).symm)

theorem delete_translation (b : Budget M q U F) (G : Canvas P) (C : G.X → Prop)
    (D : Finset G.X) (ρ : ℕ → Option G.X) :
    ChildTest G C D q (freeAfter ρ U) (fun a => F G C (restore ρ a)) := by
  induction b generalizing ρ with
  | @eq _ i j => exact child_pair ρ i j Eq ⟨_,.eq,fun _ => Iff.rfl⟩
  | @adj _ i j => exact child_pair ρ i j G.E ⟨_,.adj,fun _ => Iff.rfl⟩
  | @dist _ i j d h => exact child_pair ρ i j (fun x y => Within G.E C x d y) (child_dist h i j)
  | @mark _ i A _ => exact child_unary ρ i (A G)
  | neg _ ih => exact child_neg (ih ρ)
  | all _ ih => exact child_all (fun i => ih i ρ)
  | ex fresh _ ih => exact child_quantifier fresh ih
  | enlarge sub _ ih => exact child_weaken (ih ρ) (filter_subset_filter _ sub)

end
end SparseFO
