module
public import SparseFO.IntervalFees

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
section

variable {X : Type} {h : ℕ} (q : X → Bool) (x : ℕ)

def RunEnd : ℕ → List X → ℕ
  | o,[] => o
  | o,u::l => if q u then RunEnd (o+1) l else o

def RunHit : ℕ → List X → ℕ → Bool
  | _,[],_ => false
  | o,u::l,i => if o = i then q u else RunHit (o+1) l i

def RunFees : ℕ → List X → Bool → FeeTree X h → FeeTree X h × ℕ
  | _,[],_,t => (t,0)
  | o,u::l,p,t =>
    if q u && !p then
      let a := AddFee o (RunEnd q (o+1) l) x t 0
      let b := RunFees (o+1) l true a.1
      (b.1,a.2+b.2)
    else RunFees (o+1) l (q u) t

theorem run_visits (l : List X) (o : ℕ) (p : Bool) (t : FeeTree X h) :
    (RunFees q x o l p t).2 ≤ Starts (fun u => q u) p l * (1+4*h) := by
  induction l generalizing o p t with
  | nil => simp [RunFees,Starts]
  | cons u l ih =>
    rw [RunFees,Starts,Nat.add_mul]
    split
    · rename_i g
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at g
      rw [ite_eq_left ⟨by simp [g.2],g.1⟩,one_mul,g.1]
      exact Nat.add_le_add (fee_log _ _ _ _ _) (ih _ _ _)
    exact (ih _ _ _).trans (Nat.le_add_left _ _)

theorem run_valid (l : List X) (o : ℕ) (p : Bool) {t : FeeTree X h} (v : ValidFees t) :
    ValidFees (RunFees q x o l p t).1 := by
  induction l generalizing o p t with
  | nil => exact v
  | cons u l ih =>
    rw [RunFees]
    split
    · exact ih _ _ (valid_add_fee _ _ _ _ v)
    exact ih _ _ v

theorem run_end_le (l : List X) (o : ℕ) : o ≤ RunEnd q o l := by
  induction l generalizing o with
  | nil => exact le_rfl
  | cons u l ih =>
    rw [RunEnd]
    split
    · exact (Nat.le_succ o).trans (ih _)
    exact le_rfl

theorem hit_earlier (l : List X) {o i : ℕ} (lt : i < o) : RunHit q o l i = false := by
  induction l generalizing o with
  | nil => rfl
  | cons u l ih =>
    rw [RunHit,ite_eq_right lt.ne']
    exact ih (by omega)

end
end SparseFO
