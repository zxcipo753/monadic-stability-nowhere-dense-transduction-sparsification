module
public import SparseFO.GraphCount

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

def BoardFactor (t : ℕ) := 2 ^ (1+4*MaskCost t)

theorem ordered_count (m t : ℕ) (p : 0 < m)
    (h : ∀ u : TriplePerm m, Numberable (PermUnion u) (2*m) t) :
    m.factorial ^ 3 ≤ (2*m)^(2*m) * BoardFactor t ^ m * (3^3)^m := by
  choose f hf lt avoid using h
  let number := fun u (x : Shores m) => (⟨f u x,lt u x⟩ : Fin (2*m))
  obtain ⟨k,a,b⟩ := pad_power 2 (2*m) le_rfl (by omega)
  obtain ⟨I,fin,code,c,d⟩ := board_codes t k
  let table := fun u => TouchBox (PermUnion u) (f u)
  let encode := fun u => ((number u,code (table u)),TripleMask u)
  have inj : Injective encode := by
    intro u v e
    obtain ⟨w,g⟩ := Prod.mk.inj e
    obtain ⟨z,r⟩ := Prod.mk.inj w
    have eq : f u = f v := funext fun x => congrArg Fin.val (congrFun z x)
    have board := d _ _ (touch_widens _ _) (touch_widens _ _) (avoid u) (avoid v) r
    apply recover_triple _ g
    funext x y
    apply propext
    have cell := board _ _ ((lt u x).trans_le a) ((lt u y).trans_le a)
    exact (touch_recovers _ (hf u) _ _ _).symm.trans (cell.trans (by
      rw [eq]; exact touch_recovers _ (hf v) _ _ _))
  have ic : Fintype.card I ≤ BoardFactor t ^ m := by
    unfold BoardFactor
    rw [← pow_mul]
    apply c.trans
    apply Nat.pow_le_pow_right (by decide)
    rw [add_mul,one_mul,show 4*MaskCost t*m = (4*m)*MaskCost t by ring]
    exact Nat.add_le_add p (Nat.mul_le_mul_right _ (by omega))
  have e := Fintype.card_le_of_injective _ inj
  simp only [TriplePerm,Shores,Fintype.card_fun,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_perm,← two_mul] at e
  exact e.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ic))

theorem factorial_tail (s n : ℕ) : s ^ n ≤ (s+n).factorial := by
  induction n with
  | zero => exact Nat.factorial_pos _
  | succ n ih =>
    rw [pow_succ',← Nat.add_assoc,Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

def GrowthBase (c : ℕ) := 8^8 * c^4 * (3^3)^4

theorem triple_growth (c : ℕ) :
    ∃ m : ℕ, 0 < m ∧ (2*m)^(2*m) * c^m * (3^3)^m < m.factorial ^ 3 := by
  let s := GrowthBase c + 1
  have pos : 0 < s := Nat.succ_pos _
  refine ⟨4*s,by omega,?_⟩
  have low : s^(3*s) ≤ (4*s).factorial := by
    simpa only [show s+3*s = 4*s by omega] using factorial_tail s (3*s)
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left low 3)
  have base : 8^8 * s^8 * c^4 * (3^3)^4 < s^9 := by
    rw [show 8^8 * s^8 * c^4 * (3^3)^4 = s^8 * GrowthBase c by unfold GrowthBase; ring,
      pow_succ s 8]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.pow_pos pos)
  have e := Nat.pow_lt_pow_left base pos.ne'
  rw [show 2*(4*s) = 8*s by omega,pow_mul, mul_pow,pow_mul c,pow_mul (3^3),
    ← pow_mul s (3*s),show 3*s*3 = 9*s by omega,pow_mul s 9]
  simpa only [mul_pow] using e

theorem subcubic_unordered : ¬ OrderedBase (DegreeGraphs 3) := by
  intro h
  obtain ⟨t,b⟩ := number_degree 3 h
  obtain ⟨m,p,w⟩ := triple_growth (BoardFactor t)
  apply w.not_ge
  apply ordered_count m t p
  intro u
  simpa only [Shores,Fintype.card_sum,Fintype.card_fin,two_mul] using
    b (Shores m) (PermUnion u) (union_subcubic u).1 (union_subcubic u).2

end
end SparseFO
