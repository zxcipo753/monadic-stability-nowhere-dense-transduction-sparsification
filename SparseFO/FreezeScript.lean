module
public import SparseFO.ChildScript

@[expose] public section
open Function Finset
namespace SparseFO
variable {P J : Type} {q k Q z : ℕ} {U : Finset ℕ} {F : GTest P}
    {f : J → Ink P} {R : ReplyBits J k Q} (ρ : ℕ → Option (Fin k))

def childQuantifier (fresh : z ∉ U)
    (b : ∀ σ, ChildScript f R q (freeAfter σ (insert z U))
      (fun B a => F B.G B.part (restored B σ a))) :
    ChildScript f R (q+1) (freeAfter ρ U)
      (fun B a => Quantify z F B.G B.part (restored B ρ a)) := by
  have live : freeAfter (update ρ z none) (insert z U) = insert z (freeAfter ρ U) := by
    ext j; by_cases e : j = z <;> simp [freeAfter,e]
  have fixed (x : Fin k) : freeAfter (update ρ z (some x)) (insert z U) = freeAfter ρ U := by
    ext j; by_cases e : j = z <;> simp [freeAfter,e,fresh]
  have t := b (update ρ z none)
  rw [live] at t
  obtain ⟨T,h,e⟩ := t
  have remain : ChildScript f R (q+1) (freeAfter ρ U) (fun B a =>
      ∃ x, (B.part x ∧ x ∉ removedSet B) ∧ F B.G B.part (update (restored B ρ a) z x)) := by
    refine ⟨_,.ex (fun m => fresh (mem_filter.mp m).1) h,fun B r a => ?_⟩
    apply exists_congr; intro x
    apply and_congr_right; intro _
    exact (e B r (update a z x)).trans (iff_of_eq (congrArg (F B.G B.part)
      (restored_update B ρ a z none x)))
  have gone (i : Fin k) : ChildScript f R (q+1) (freeAfter ρ U) (fun B a =>
      B.part (B.gone i) ∧ F B.G B.part (update (restored B ρ a) z (B.gone i))) := by
    have u := b (update ρ z (some i))
    rw [fixed] at u
    obtain ⟨S,g,j⟩ := u
    refine childAnd (childBit .member i) ⟨S,widenScript (fun _ => id) g (Nat.le_succ _),?_⟩
    intro B r a
    have y := restored_update B ρ a z (some i) (a z)
    have same : update a z (a z) = a := by funext l; by_cases v : l = z <;> simp [v]
    exact (j B r a).trans (iff_of_eq (congrArg (F B.G B.part)
      ((congrArg (restored B (update ρ z (some i))) same.symm).trans y)))
  refine childCongr (childOr remain (childSome gone)) ?_
  intro B _ a
  rw [Quantify,live_choices B.part (removedSet B)]
  exact or_congr Iff.rfl (removed_some B (fun y =>
    B.part y ∧ F B.G B.part (update (restored B ρ a) z y))).symm
structure ColumnRef (f : J → Ink P) (A : Ink P) : Type 1 where
  index : J
  correct : A = f index

def freezeScript (r : ReplyBits J k Q) :
    {q : ℕ} → {U : Finset ℕ} → {F : GTest P} →
    TestScript (ColumnRef f) q U F → q ≤ Q → (ρ : ℕ → Option (Fin k)) →
    ChildScript f r q (freeAfter ρ U) (fun B a => F B.G B.part (restored B ρ a))
  | _,_,_,@TestScript.eq _ _ _ i j,_,ρ =>
    childPair ρ i j (fun _ => Eq) Frozen.same (fun _ _ _ => eq_comm)
      (fun _ _ _ => Iff.rfl) ⟨_,.eq,fun _ _ _ => Iff.rfl⟩
  | _,_,_,@TestScript.adj _ _ _ i j,_,ρ =>
    childPair ρ i j (fun B => B.G.E) Frozen.neighbor
      (fun B x y => ⟨B.G.simple.2 x y,B.G.simple.2 y x⟩)
      (fun _ _ _ => Iff.rfl) ⟨_,.adj,fun _ _ _ => Iff.rfl⟩
  | _,_,_,@TestScript.dist _ _ _ i j d h,le,ρ =>
    childPair ρ i j (fun B x y => Within B.G.E B.part x d y)
      (fun z => .ball z ⟨d,Nat.lt_succ_of_le (h.trans (span_mono le))⟩)
      (fun B _ _ => ⟨path_back B.G.simple,path_back B.G.simple⟩) (fun _ _ _ => Iff.rfl)
      (childDistance h le i j)
  | _,_,_,.mark ⟨j,rfl⟩,_,ρ => childOne ρ _ (.old j)
  | _,_,_,.neg t,le,ρ => childNeg (freezeScript r t le ρ)
  | _,_,_,@TestScript.all _ _ _ _ I fi de g t,le,ρ =>
    letI := fi
    letI := de
    childAll (u := fun i B a => g i B.G B.part (restored B ρ a))
      (fun i => freezeScript r (t i) le ρ)
  | _,_,_,.ex h t,le,ρ => childQuantifier ρ h (freezeScript r t (by omega))
  | _,_,_,.enlarge h t,le,ρ => childWiden (freezeScript r t le ρ) (filter_subset_filter _ h)

end SparseFO
