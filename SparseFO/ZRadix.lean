module
public import SparseFO.ZBinaryInput

@[expose] public section
open Function Finset Encodable
namespace SparseFO

/-- All dictionaries used by this order have size independent of m.
In particular, no sorting of codes of functions into Fin m occurs. -/
def numberedSlots (A : Type) [Fintype A] [Encodable A] (m : ℕ) :
    (A → Fin m) ≃ Fin (m^Fintype.card A) :=
  (Equiv.arrowCongr fintypeEquivFin (Equiv.refl _)).trans (lexSlots m _)

def radixOrder (I A : Type) [Fintype I] [Fintype A] [Encodable I] [Encodable A] (m : ℕ) :
    CandidateOrder I A (Fin m) (Fintype.card I * m^Fintype.card A) :=
  ((Equiv.prodCongr fintypeEquivFin (numberedSlots A m)).trans finProdFinEquiv).symm

variable {I A : Type} [Fintype I] [Fintype A] [Encodable I] [Encodable A] {m : ℕ}
    (j : Fin (Fintype.card I * m^Fintype.card A))

theorem radix_tag : (radixOrder I A m j).1 =
    fintypeEquivFin.symm j.divNat := rfl

theorem radix_slot (a : A) : ((radixOrder I A m j).2 a).val =
    j.val % m^Fintype.card A / m^(fintypeEquivFin a).rev.val % m :=
  lex_digit j.modNat (fintypeEquivFin a)

theorem radix_rank (i : I) (v : A → Fin m) :
    ((radixOrder I A m).symm (i,v)).val =
      (∑ t : Fin (Fintype.card A), (v (fintypeEquivFin.symm t.rev)).val * m^t.val) +
       m^Fintype.card A * (fintypeEquivFin i).val := rfl

/-- Unary quotient and remainder by repeated subtraction. Charge two scans
of the compared tracks at each trial, including the failed trial. -/
def splitCounter (d : ℕ) (v : ℕ) : ℕ × ℕ × ℕ :=
  if _h : 0 < d ∧ d ≤ v then
    let p := splitCounter d (v-d)
    (p.1+1,p.2.1,p.2.2 + 4*(v+d+1))
  else (0,v,4*(v+d+1))
termination_by v

theorem split_counter (d v : ℕ) :
    (splitCounter d v).1 = v / d ∧ (splitCounter d v).2.1 = v % d ∧
    (splitCounter d v).2.2 ≤ (v+1)*(4*(v+d+1)) := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    rw [splitCounter,Nat.div_eq_ite,Nat.mod_eq_ite]
    split
    next t =>
      obtain ⟨a,b,e⟩ := ih (v-d) (by omega)
      simp only [a,b,true_and]
      have u := e.trans (Nat.mul_le_mul (show v-d+1 ≤ v by omega)
        (show 4*(v-d+d+1) ≤ 4*(v+d+1) by omega))
      rw [Nat.succ_mul v]; exact Nat.add_le_add_right u _
    simp only [true_and,Nat.succ_mul,Nat.le_add_left]

def splitPrice (v : ℕ) := (v+1)*(4*(v+v+1))

theorem split_price {d v b : ℕ} (a : d ≤ b) (h : v ≤ b) :
    (splitCounter d v).2.2 ≤ splitPrice b :=
  (split_counter d v).2.2.trans (Nat.mul_le_mul (by omega) (by omega))

/-- Size, not value, of a counter in the polynomial calculus. -/
def linearSlot : LoopBound := ⟨1,1⟩

theorem linear_slot (m : ℕ) : m+1 ≤ linearSlot.atSize m := by simp [linearSlot,LoopBound.atSize]

def splitBudget (p : LoopBound) := (p.plus (.fixed 1)).times
    ((LoopBound.fixed 4).times ((p.plus p).plus (.fixed 1)))

theorem split_budget {b : ℕ} {p : LoopBound} (h : b ≤ p.atSize m) :
    splitPrice b ≤ (splitBudget p).atSize m :=
  loops_times (loops_plus h (loops_fixed _ _)) (loops_times (loops_fixed _ _)
    (loops_plus (loops_plus h h) (loops_fixed _ _)))

end SparseFO
