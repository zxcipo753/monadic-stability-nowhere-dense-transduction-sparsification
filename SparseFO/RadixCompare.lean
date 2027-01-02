module
public import SparseFO.IntervalSchedule

@[expose] public section
open Function Finset Encodable
namespace SparseFO
variable {d m : ℕ}

def digitsBefore (v w : Fin d → Fin m) :=
  ∃ i, v i < w i ∧ ∀ j, i < j → v j = w j

theorem digits_step (v w : Fin (d+1) → Fin m) :
    digitsBefore v w ↔ v (Fin.last d) < w (Fin.last d) ∨
      (v (Fin.last d) = w (Fin.last d) ∧
        digitsBefore (v ∘ Fin.castSucc) (w ∘ Fin.castSucc)) := by
  constructor
  · rintro ⟨i,l,t⟩
    cases i using Fin.lastCases with
    | last => exact .inl l
    | cast i =>
      exact .inr ⟨t _ (Fin.castSucc_lt_last i),i,l,fun j e => t _ (Fin.castSucc_lt_castSucc_iff.mpr e)⟩
  rintro (l|⟨eq,i,l,t⟩)
  · exact ⟨_,l,fun j e => False.elim ((Fin.le_last j).not_gt e)⟩
  refine ⟨i.castSucc,l,?_⟩
  intro j
  cases j using Fin.lastCases with
  | last => exact fun _ => eq
  | cast j => exact fun e => t _ (Fin.castSucc_lt_castSucc_iff.mp e)

theorem digit_block_order {a b c e r : ℕ} (ha : a < r) (hb : b < r) :
    a+r*c < b+r*e ↔ c < e ∨ c = e ∧ a < b := by
  rcases lt_trichotomy c e with h|h|h
  · have g := Nat.mul_le_mul_left r h
    rw [Nat.mul_succ] at g
    omega
  · subst c; omega
  have g := Nat.mul_le_mul_left r h
  rw [Nat.mul_succ] at g
  omega

theorem digits_order (v w : Fin d → Fin m) :
    (finFunctionFinEquiv v).val < (finFunctionFinEquiv w).val ↔ digitsBefore v w := by
  induction d with
  | zero => simp [digitsBefore]
  | succ d ih =>
    have digit (v : Fin (d+1) → Fin m) : (finFunctionFinEquiv v).val =
        (finFunctionFinEquiv (v ∘ Fin.castSucc)).val + m^d * (v (Fin.last d)).val := by
      rw [finFunctionFinEquiv_apply,Fin.sum_univ_castSucc,finFunctionFinEquiv_apply]
      simp only [Function.comp_apply,Fin.val_castSucc,Fin.val_last,mul_comm]
    rw [digit,digit,digit_block_order (Fin.isLt _) (Fin.isLt _),ih,digits_step]
    simp only [Fin.lt_def,Fin.ext_iff]

variable {I A : Type} [Fintype I] [Fintype A] [Encodable I] [Encodable A]

def digitSlot (A : Type) [Fintype A] [Encodable A] (j : Fin (Fintype.card A)) : A :=
  fintypeEquivFin.symm j.rev

theorem rank_order (i k : I) (v w : A → Fin m) :
    ((radixOrder I A m).symm (i,v)).val < ((radixOrder I A m).symm (k,w)).val ↔
    fintypeEquivFin i < fintypeEquivFin k ∨
      (i = k ∧ digitsBefore (v ∘ digitSlot A) (w ∘ digitSlot A)) := by
  rw [radix_rank,radix_rank]
  have h := digit_block_order (c := (fintypeEquivFin i).val) (e := (fintypeEquivFin k).val)
    (finFunctionFinEquiv (v ∘ digitSlot A)).isLt (finFunctionFinEquiv (w ∘ digitSlot A)).isLt
  rw [digits_order,← Fin.ext_iff,Equiv.apply_eq_iff_eq] at h
  exact h

end SparseFO
