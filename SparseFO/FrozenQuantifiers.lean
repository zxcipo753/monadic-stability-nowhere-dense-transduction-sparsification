module
public import SparseFO.FrozenTests

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {P J : Type} {q k Q z : ℕ} {U : Finset ℕ} {F : GTest P}
    {f : J → Ink P} {R : RepliesAt J k Q} (ρ : ℕ → Option (Fin k))

theorem frozen_quantifier (fresh : z ∉ U)
    (b : ∀ σ, FrozenTest f R q (freeAfter σ (insert z U))
      (fun B a => F B.G B.part (restored B σ a))) :
    FrozenTest f R (q+1) (freeAfter ρ U)
      (fun B a => Quantify z F B.G B.part (restored B ρ a)) := by
  have live : freeAfter (update ρ z none) (insert z U) = insert z (freeAfter ρ U) := by
    ext j; by_cases e : j = z <;> simp [freeAfter,e]
  have fixed (x : Fin k) : freeAfter (update ρ z (some x)) (insert z U) = freeAfter ρ U := by
    ext j; by_cases e : j = z <;> simp [freeAfter,e,fresh]
  have t := b (update ρ z none)
  rw [live] at t
  obtain ⟨T,h,e⟩ := t
  have remain : FrozenTest f R (q+1) (freeAfter ρ U) (fun B a =>
      ∃ x, (B.part x ∧ x ∉ removedSet B) ∧ F B.G B.part (update (restored B ρ a) z x)) := by
    refine ⟨_,.ex (fun m => fresh (mem_filter.mp m).1) h,fun B r a => ?_⟩
    apply exists_congr; intro x
    apply and_congr_right; intro _
    exact (e B r (update a z x)).trans (iff_of_eq (congrArg (F B.G B.part)
      (restored_update B ρ a z none x)))
  have gone (i : Fin k) : FrozenTest f R (q+1) (freeAfter ρ U) (fun B a =>
      B.part (B.gone i) ∧ F B.G B.part (update (restored B ρ a) z (B.gone i))) := by
    have u := b (update ρ z (some i))
    rw [fixed] at u
    obtain ⟨S,g,j⟩ := u
    refine frozen_and (frozen_bit .member i) ⟨S,budget_raise g (fun _ => id) (Nat.le_succ _),?_⟩
    intro B r a
    have y := restored_update B ρ a z (some i) (a z)
    have same : update a z (a z) = a := by funext l; by_cases v : l = z <;> simp [v]
    exact (j B r a).trans (iff_of_eq (congrArg (F B.G B.part)
      ((congrArg (restored B (update ρ z (some i))) same.symm).trans y)))
  refine frozen_congr (frozen_or remain (frozen_some gone)) ?_
  intro B _ a
  rw [Quantify,live_choices B.part (removedSet B)]
  exact or_congr Iff.rfl (removed_some B (fun y =>
    B.part y ∧ F B.G B.part (update (restored B ρ a) z y))).symm

theorem freeze_test (b : Budget (InColumns f) q U F) (le : q ≤ Q) (r : RepliesAt J k Q) :
    FrozenTest f r q (freeAfter ρ U) (fun B a => F B.G B.part (restored B ρ a)) := by
  induction b generalizing ρ with
  | @eq _ i j =>
    exact frozen_pair ρ i j (fun _ => Eq) Frozen.same (fun _ _ _ => eq_comm)
      (fun _ _ _ => Iff.rfl) ⟨_,.eq,fun _ _ _ => Iff.rfl⟩
  | @adj _ i j =>
    exact frozen_pair ρ i j (fun B => B.G.E) Frozen.neighbor
      (fun B x y => ⟨B.G.simple.2 x y,B.G.simple.2 y x⟩)
      (fun _ _ _ => Iff.rfl) ⟨_,.adj,fun _ _ _ => Iff.rfl⟩
  | @dist _ i j d h =>
    exact frozen_pair ρ i j (fun B x y => Within B.G.E B.part x d y)
      (fun z => .ball z ⟨d,Nat.lt_succ_of_le (h.trans (span_mono le))⟩)
      (fun B _ _ => ⟨path_back B.G.simple,path_back B.G.simple⟩) (fun _ _ _ => Iff.rfl)
      (frozen_distance h le i j)
  | @mark _ i A h =>
    obtain ⟨j,rfl⟩ := h
    exact frozen_one ρ i (.old j)
  | neg _ ih => exact frozen_neg (ih ρ le)
  | all _ ih => exact frozen_all fun i => ih i ρ le
  | ex fresh _ ih => exact frozen_quantifier ρ fresh fun σ => ih σ (by omega)
  | enlarge sub _ ih => exact frozen_sub (ih ρ le) (filter_subset_filter _ sub)

end
end SparseFO
