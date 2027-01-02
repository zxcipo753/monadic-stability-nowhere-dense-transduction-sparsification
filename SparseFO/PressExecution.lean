module
public import SparseFO.PressScan

@[expose] public section
open Function Finset
namespace SparseFO


variable {n Q l C : ℕ} {I P : Type} {g : BitStore} {E : Fin n → Fin n → Prop}

theorem press_execution (e : ShowsGraph g E) (b : ℕ) (x : Fin n) (r : ScanRecipe Q l P)
    (c : BinderFiles r) (F : TrailStack n l) (d : BitStore) (jobs : PinJobs n P I) (f : PinMap n P I)
    (short : ShortStack F (Radius Q)) (packed : PackedMask n d)
    (pins : PinBudget C jobs f) (cap : 8*n+2*countRecipe r+10 ≤ C) :
    Makes C (scanCharge g b x r F d) (weave g b x r c F d jobs) (numericScan g b x r c F d f) := by
  induction r generalizing I d with
  | read j =>
    rw [weave,numericScan,scanCharge,dispatchVisits,physicalSites]
    exact press_slots x d _ _ (fun y => press_wire _ _ (pins j y) (by omega)) (by omega)
  | @combine l P J fi de src tab ih =>
    rw [weave,numericScan,charge_combine]
    rw [countRecipe] at cap
    exact press_combine _ _ _ _ _ _ _ (fun i =>
      ih i (c.2 i) F d jobs f short packed pins (by
        have := summand_le (fun j => countRecipe (src j)) i; omega)) (by omega)
  | any src ih =>
    rw [weave,numericScan]
    rw [countRecipe] at cap
    have t := ih c F d jobs f short packed pins (by omega)
    rw [scanCharge,dispatchVisits,physicalSites]
    exact press_lookup _ _ _ _ _ _ t (fun _ _ => ⟨rfl,le_rfl⟩) (by omega)
  | around z src ih =>
    rw [weave,numericScan]
    rw [countRecipe] at cap
    have t := ih c F d jobs f short packed pins (by omega)
    refine makes_extra (press_around g d x b z _ _ t (by omega)) ?_
    rw [scanCharge,scanCharge,dispatchVisits,physicalSites]
    omega
  | @split l P J fi de src sub old child =>
    rw [countRecipe] at cap
    have big : 8*n+2*dropSlots Q l+8 ≤ C := by omega
    rw [weave,numericScan,Makes,press_result,press_cost,(scan_live n d).1,(scan_live n d).2]
    split
    next live =>
      have prev := fun i => old i (c.2.2.1 i) F d jobs f short packed pins (by
        have := summand_le (fun j => countRecipe (src j)) i; omega)
      let _ : DecidableEq (Frozen J (dropSlots Q l) Q) := sameFrozen
      have h (z v) : 8*n+2*countRecipe (sub z v)+10 ≤ C := by
        have := summand_le (fun j => ∑ i, countRecipe (sub j i)) z
        have := summand_le (fun i => countRecipe (sub z i)) v
        omega
      have ch : ChildWorks C
          (fun G D z v u => weave g b x (sub z v) (c.2.2.2 z v) G D u)
          (fun G D z v a => numericScan g b x (sub z v) (c.2.2.2 z v) G D a)
          (fun G D z v => scanCharge g b x (sub z v) G D) (J := J) (Q := Q) (l := l) :=
        fun G D s m z v u a w => child z v (c.2.2.2 z v) G D u a s m w (h z v)
      obtain ⟨eq,cost⟩ := press_dispatch F x Q b c.1 c.2.1 _ _ _ _ _ _ prev ch e packed short live big
      refine ⟨eq,?_⟩
      rw [charge_split _ _ _ _ _ _ _ live,add_assoc _ (_ + _)]
      rw [add_comm (2*n+2)]
      exact (Nat.add_le_add_left (show 2*n+2 ≤ C-2 by omega) _).trans cost
    next dead =>
      rw [scanCharge,dispatchVisits,physicalSites,ite_eq_right dead,ite_eq_right dead]
      obtain ⟨eq,cost⟩ := empty_combine (I := I) x d (C := C) (by omega)
      exact ⟨eq,by rw [add_comm (2*n+2),zero_add,mul_zero,zero_add]; exact cost⟩

end SparseFO
