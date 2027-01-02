module
public import SparseFO.RackArray

@[expose] public section
open Function Finset
namespace SparseFO

variable {Q l k : ℕ} {P I : Type}

theorem save_order_steps [Fintype I] (x y : BinderOrder I) :
    (saveOrder x).steps = (saveOrder y).steps := by
  simp only [saveOrder,FormJob.steps,FormJob.pair,FormJob.map]

theorem order_steps (r : ScanRecipe Q l P) (c d : BinderFiles r) :
    (saveOrders r c).steps = (saveOrders r d).steps := by
  induction r with
  | read => rfl
  | any _ ih | around _ _ ih => exact ih c d
  | combine _ _ ih =>
    simp only [saveOrders,FormJob.pair,FormJob.map,FormJob.steps,
      save_order_steps c.1 d.1,fun j => ih j (c.2 j) (d.2 j)]
  | split _ _ ih sh =>
    simp only [saveOrders,FormJob.pair,FormJob.map,FormJob.steps,
      save_order_steps c.1 d.1,save_order_steps c.2.1 d.2.1,
      fun j => ih j (c.2.2.1 j) (d.2.2.1 j),
      fun z a => sh z a (c.2.2.2 z a) (d.2.2.2 z a)]

def orderFee (r : ScanRecipe Q l P) :=
  (binderFiles r).lift (fun c => (saveOrders r c).steps) (order_steps r)

theorem order_fee (r : ScanRecipe Q l P) : orderFee r = ordersPrice r := by
  let _ := orders_finite r
  let _ := Fintype.ofFinite (BinderFiles r)
  unfold orderFee
  generalize binderFiles r = x
  induction x using Trunc.ind with
  | _ o =>
    change (saveOrders r o).steps = ordersPrice r
    exact le_antisymm (orders_price r o) (Finset.sup_le fun d _ => (order_steps r d o).le)

def pressFee (p : GraphQuestion P k) (j : ℕ) :=
  directoryRate p j + ((specializeJob p j).steps + orderFee ((emitQuestion p).2 j))

theorem press_fee (p : GraphQuestion P k) : pressFee p = pressRate p := by
  funext j
  rw [pressFee,order_fee]
  rfl

end SparseFO
