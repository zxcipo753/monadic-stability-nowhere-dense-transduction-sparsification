module
public import SparseFO.TableTransition

@[expose] public section
open Function Finset
namespace SparseFO


variable {e : EnumPlan} {x y : TrialStack} {d : ℕ}

theorem retired_path (h : MillPath e x d y) (v : x = .retired) : y = .retired := by
  induction h with
  | stay => exact v
  | tick u _ ih =>
    rw [v,trialStep] at u
    exact ih (congrArg Prod.snd u.symm)

theorem delivered_path {p q : Prog} (h : MillPath e x d y) (w : y = .publish p q) :
    ∃ n, ReachesOutput (trialDelivery e) x n (p,q) ∧ n ≤ d+1 := by
  induction h with
  | stay =>
    subst_vars
    exact ⟨1,.last rfl,le_rfl⟩
  | @tick x y z t a u r ih =>
    obtain ⟨n,o,le⟩ := ih w
    have next : trialDelivery e x = .inr y := by
      cases x with
      | publish p' q' =>
        rw [trialStep] at u
        have eq : y = .retired := congrArg Prod.snd u.symm
        exact False.elim (by have := retired_path r eq; simp [w] at this)
      | _ => exact congrArg (Sum.inr ∘ Prod.snd) u
    have := event_positive a
    exact ⟨n+1,.next next o,by omega⟩

theorem path_time {p q : Prog} (h : MillPath e x d y) (w : y = .publish p q)
    {a b : Prog} {k : ℕ} (v : MillPath e x k (.publish a b)) :
    d = k ∧ p = a ∧ q = b := by
  induction h generalizing k with
  | stay =>
    subst_vars
    cases v with
    | stay => exact ⟨rfl,rfl,rfl⟩
    | tick h r =>
      rw [trialStep] at h
      have := retired_path r (congrArg Prod.snd h.symm)
      contradiction
  | tick u r ih =>
    cases v with
    | stay =>
      rw [trialStep] at u
      have := retired_path r (congrArg Prod.snd u.symm)
      simp [w] at this
    | tick h j =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (u.symm.trans h)
      obtain ⟨rfl,rfl,rfl⟩ := ih w j
      exact ⟨rfl,rfl,rfl⟩

end SparseFO
