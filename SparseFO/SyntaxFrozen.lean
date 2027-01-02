module
public import SparseFO.SyntaxLocal

@[expose] public section
open Function Finset
namespace SparseFO


variable {P J : Type} {q k Q z i : ℕ} {U : Finset ℕ} {F : GTest P}
    {f : J → Ink P} {R : ReplyBits J k Q} (ρ : ℕ → Option (Fin k))

def finiteQuantifier (fresh : z ∉ U)
    (b : ∀ s : Option (Fin k), ChildScript f R q (freeAfter (update ρ z s) (insert z U))
      (fun B a => F B.G B.part (restored B (update ρ z s) a))) :
    ChildScript f R (q+1) (freeAfter ρ U)
      (fun B a => Quantify z F B.G B.part (restored B ρ a)) := by
  have live : freeAfter (update ρ z none) (insert z U) = insert z (freeAfter ρ U) := by
    ext j; by_cases e : j = z <;> simp [freeAfter,e]
  have fixed (x : Fin k) : freeAfter (update ρ z (some x)) (insert z U) = freeAfter ρ U := by
    ext j; by_cases e : j = z <;> simp [freeAfter,e,fresh]
  have t := b none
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
    have u := b (some i)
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


def quantifierJob (fresh : z ∉ U)
    (b : ∀ σ, ChildScript f R q (freeAfter σ (insert z U))
      (fun B a => F B.G B.part (restored B σ a)))
    (jobs : ∀ σ, FormJob (b σ)) : FormJob (childQuantifier ρ fresh b) :=
  (FormJob.table (v := fun s => b (update ρ z s))
    (fun s => jobs (update ρ z s))).map (finiteQuantifier (F := F) ρ fresh)

def frozenJob (r : ReplyBits J k Q) :
    {q : ℕ} → {U : Finset ℕ} → {F : GTest P} →
    (t : TestScript (ColumnRef f) q U F) → (le : q ≤ Q) → (σ : ℕ → Option (Fin k)) →
    FormJob (freezeScript r t le σ)
  | _,_,_,.eq,_,_ => .record _
  | _,_,_,.adj,_,_ => .record _
  | _,_,_,.dist _,_,_ => .record _
  | _,_,_,.mark _,_,_ => .record _
  | _,_,_,.neg t,le,σ => (frozenJob r t le σ).map childNeg
  | _,_,_,@TestScript.all _ _ _ _ I _ _ g t,le,σ =>
    (FormJob.table (v := fun i => freezeScript r (t i) le σ)
      (fun i => frozenJob r (t i) le σ)).map
        (childAll (u := fun i B a => g i B.G B.part (restored B σ a)))
  | _,_,_,.ex h t,le,σ =>
    quantifierJob σ h (freezeScript r t (by omega)) (frozenJob r t (by omega))
  | _,_,_,.enlarge h t,le,σ =>
    (frozenJob r t le σ).map (fun y => childWiden y (filter_subset_filter _ h))

def requestJob (t : TestScript (ColumnRef f) Q {i} F) (a : Option (Fin k)) (r : ReplyBits J k Q) :
    FormJob (childRequest t a r) := by
  have h : AtSlot a.isNone i = freeAfter (fun _ => a) {i} := by
    cases a <;> simp [AtSlot,freeAfter]
  exact (frozenJob r t le_rfl (fun _ => a)).map (fun y =>
    cast (congrArg (fun V => ChildScript f r Q V
      (fun B u => F B.G B.part (restored B (fun _ => a) u))) h.symm) y)

def collectJob {M : Ink P → Type 1} :
    {q : ℕ} → {U : Finset ℕ} → {F : GTest P} →
    (t : TestScript M q U F) → FormJob (collectScript t)
  | _,_,_,.eq => .record _
  | _,_,_,.adj => .record _
  | _,_,_,.dist _ => .record _
  | _,_,_,.mark _ => .record _
  | _,_,_,.neg t => (collectJob t).map negateCollection
  | _,_,_,.enlarge s t => (collectJob t).map (enlargeCollection s)
  | _,_,_,.ex e t => (collectJob t).map (bindCollection e)
  | _,_,_,@TestScript.all _ _ _ _ I _ _ g t =>
    (FormJob.table (v := fun i => collectScript (t i)) (fun i => collectJob (t i))).map
      (joinCollection (g := g))

end SparseFO
