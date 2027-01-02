module
public import SparseFO.RangeFees

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
section

variable {X : Type} {h : ℕ} {T : FeeTree X h}

/-- Increment on a half-open interval. The second component is
the number of tree nodes visited, including disjoint siblings. -/
def AddFee (a b x : ℕ) : {h : ℕ} → FeeTree X h → ℕ → FeeTree X h × ℕ
  | _,.tip k,o => (.tip (if a ≤ o ∧ o < b then RaiseKey x k else k),1)
  | _,@FeeTree.fork _ h d k l r,o =>
    if b ≤ o ∨ o+2^(h+1) ≤ a then (.fork d k l r,1)
    else if a ≤ o ∧ o+2^(h+1) ≤ b then (RaiseFees x (.fork d k l r),1)
    else
      let u := AddFee a b x l o
      let v := AddFee a b x r (o+2^h)
      (PackFees d u.1 v.1,u.2+v.2+1)

theorem valid_add_fee (a b x o : ℕ) (v : ValidFees T) : ValidFees (AddFee a b x T o).1 := by
  induction T generalizing o with
  | tip => trivial
  | fork d _ _ _ ih jh =>
    rw [AddFee]
    split
    · exact v
    split
    · exact valid_raise _ v
    exact valid_pack _ (ih _ v.2.1) (jh _ v.2.2)

theorem raise_commute (x y : ℕ) (k : FeeKey X) :
    RaiseKey x (RaiseKey y k) = RaiseKey y (RaiseKey x k) := by rw [raise_sum,raise_sum,add_comm]

theorem read_add_fee (a b x : ℕ) (T : FeeTree X h) (o i : ℕ) (p : o ≤ i) (q : i < o+2^h) :
    ReadFee (AddFee a b x T o).1 o i =
      if a ≤ i ∧ i < b then RaiseKey x (ReadFee T o i) else ReadFee T o i := by
  induction T generalizing o with
  | tip =>
    rw [show i = o by simp at q; omega]
    rfl
  | @fork h d k l r ih jh =>
    rw [AddFee]
    split
    · rw [ite_eq_right (by omega : ¬(a ≤ i ∧ i < b))]
    split
    · rw [ite_eq_left (by omega : a ≤ i ∧ i < b)]
      exact read_raise x (.fork d k l r) o i
    rw [pow_succ] at q
    simp only [PackFees,ReadFee]
    split
    · rw [ih o p (by omega)]
      split
      · exact raise_commute _ _ _
      rfl
    rw [jh (o+2^h) (by omega) (by omega)]
    split
    · exact raise_commute _ _ _
    rfl

def CutsInside (o t a : ℕ) := if o < a ∧ a < t then 1 else 0

theorem cuts_split (o t s a : ℕ) (p : o ≤ t) (q : t ≤ s) :
    CutsInside o t a + CutsInside t s a ≤ CutsInside o s a := by
  unfold CutsInside
  split_ifs <;> omega

def CutCount (o t a b : ℕ) := CutsInside o t a + CutsInside o t b

theorem fee_visits (a b x : ℕ) (T : FeeTree X h) (o : ℕ) :
    (AddFee a b x T o).2 ≤ 1 + 2*h * CutCount o (o+2^h) a b := by
  induction T generalizing o with
  | tip => simp [AddFee]
  | @fork h d k l r ih jh =>
    rw [AddFee]
    split
    · exact Nat.le_add_right _ _
    split
    · exact Nat.le_add_right _ _
    have s : 1 ≤ CutCount o (o+2^(h+1)) a b := by
      unfold CutCount CutsInside
      split_ifs <;> omega
    have t : CutCount o (o+2^h) a b + CutCount (o+2^h) (o+2^h+2^h) a b ≤
        CutCount o (o+2^(h+1)) a b := by
      unfold CutCount
      have q : o+2^h+2^h = o+2^(h+1) := by rw [pow_succ]; omega
      rw [← q]
      have := cuts_split o (o+2^h) (o+2^h+2^h) a (by omega) (by omega)
      have := cuts_split o (o+2^h) (o+2^h+2^h) b (by omega) (by omega)
      omega
    have u := Nat.mul_le_mul_left (2*h) t
    rw [Nat.mul_add] at u
    have lq := ih o
    have rq := jh (o+2^h)
    dsimp only
    rw [Nat.mul_succ,Nat.add_mul]
    omega

theorem fee_log (a b x : ℕ) (T : FeeTree X h) (o : ℕ) :
    (AddFee a b x T o).2 ≤ 1 + 4*h := by
  apply (fee_visits a b x T o).trans
  have u : CutCount o (o+2^h) a b ≤ 2 := by unfold CutCount CutsInside; split_ifs <;> omega
  have := Nat.mul_le_mul_left (2*h) u
  omega

end
end SparseFO
