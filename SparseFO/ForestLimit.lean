module
public import SparseFO.ForestRows
public import SparseFO.Ultra

@[expose] public section
open Function Filter
open scoped Classical
namespace SparseFO

variable {A : Type} {Y : A → Type} {E : ∀ i, Y i → Y i → Prop} {U : Ultrafilter A}

noncomputable def Across (U : Ultrafilter A) (E : ∀ i, Y i → Y i → Prop)
    (x y : Ultra U Y) := Mean U fun i => E i (x.out i) (y.out i)

theorem factors_agree (U : Ultrafilter A) (x : ∀ i, Y i) :
    Mean U fun i => (LiftPoint U x).out i = x i := (lift_equal U _ _).mp (Quotient.out_eq _)

theorem across_lift (x y : ∀ i, Y i) :
    Across U E (LiftPoint U x) (LiftPoint U y) ↔ Mean U fun i => E i (x i) (y i) :=
  eventually_congr (((factors_agree U x).and (factors_agree U y)).mono fun i h => by rw [h.1,h.2])

theorem across_simple (s : ∀ i, Simple (E i)) : Simple (Across U E) := by
  constructor
  · intro x h
    obtain ⟨i,t⟩ := h.exists
    exact (s i).1 _ t
  exact fun _ _ h => h.mono fun i e => (s i).2 _ _ e

theorem across_within {P : ∀ i, Y i → Prop} {Q : Ultra U Y → Prop}
    (g : ∀ x : ∀ i, Y i, Q (LiftPoint U x) ↔ Mean U fun i => P i (x i))
    (x y : ∀ i, Y i) (n : ℕ) :
    Within (Across U E) Q (LiftPoint U x) n (LiftPoint U y) ↔
    Mean U fun i => Within (E i) (P i) (x i) n (y i) := by
  induction n generalizing y with
  | zero => simp only [Within,g,lift_equal,Mean,eventually_and]
  | succ n ih =>
    constructor
    · rintro (t|⟨h,z,d,e⟩)
      · exact ((ih y).mp t).mono fun _ a => Or.inl a
      have r := (ih z.out).mp (by rwa [show LiftPoint U z.out = z from Quotient.out_eq _])
      have f := (across_lift (E := E) (U := U) z.out y).mp (by
        rwa [show LiftPoint U z.out = z from Quotient.out_eq _])
      exact ((g y).mp h |>.and (r.and f)).mono fun i a =>
        Or.inr ⟨a.1,_,a.2.1,a.2.2⟩
    intro t
    by_cases h : Mean U fun i => Within (E i) (P i) (x i) n (y i)
    · exact Or.inl ((ih y).mpr h)
    have q := t.and ((mean_neg U _).mpr h)
    have f (i) : ∃ z : Y i, Within (E i) (P i) (x i) (n+1) (y i) →
        ¬ Within (E i) (P i) (x i) n (y i) →
        P i (y i) ∧ Within (E i) (P i) (x i) n z ∧ E i z (y i) := by
      by_cases e : Within (E i) (P i) (x i) (n+1) (y i) ∧ ¬ Within (E i) (P i) (x i) n (y i)
      · obtain ⟨a,z,b,c⟩ := Or.resolve_left e.1 e.2
        exact ⟨z,fun _ _ => ⟨a,b,c⟩⟩
      exact ⟨x i,fun a b => (e ⟨a,b⟩).elim⟩
    choose z hz using f
    exact Or.inr ⟨(g y).mpr (q.mono fun i a => (hz i a.1 a.2).1),LiftPoint U z,
      (ih z).mpr (q.mono fun i a => (hz i a.1 a.2).2.1),
      (across_lift z y).mpr (q.mono fun i a => (hz i a.1 a.2).2.2)⟩

theorem across_tree (h : ∀ r, Mean U fun i => NoReturn (E i) r) (r : ℕ) :
    NoReturn (Across U E) r := by
  intro z x y
  induction z using Quotient.inductionOn with | _ z =>
  induction x using Quotient.inductionOn with | _ x =>
  induction y using Quotient.inductionOn with | _ y =>
  change Across U E (LiftPoint U z) (LiftPoint U x) → Across U E (LiftPoint U z) (LiftPoint U y) →
    Within (Across U E) (· ≠ LiftPoint U z) (LiftPoint U x) r (LiftPoint U y) →
    LiftPoint U x = LiftPoint U y
  intro a b w
  have g (v : ∀ i, Y i) : LiftPoint U v ≠ LiftPoint U z ↔ Mean U fun i => v i ≠ z i :=
    (not_congr (lift_equal U _ _)).trans (mean_neg U _).symm
  have walk := (across_within (P := fun i => (· ≠ z i)) (Q := (· ≠ LiftPoint U z)) g x y r).mp w
  exact (lift_equal U _ _).mpr (((h r).and (((across_lift _ _).mp a).and
    (((across_lift _ _).mp b).and walk))).mono fun i d => d.1 _ _ _ d.2.1 d.2.2.1 d.2.2.2)

end SparseFO
