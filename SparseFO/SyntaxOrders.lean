module
public import SparseFO.SyntaxDepth
public import SparseFO.NumericScan

@[expose] public section
open Function Finset
namespace SparseFO


variable {P I : Type} {Q k l : ℕ}

abbrev SmallBox (A : Type) := ULift.{1} A

def saveOrder [Fintype I] (o : BinderOrder I) : FormJob (ULift.up.{1,0} o) := by
  let left := FormJob.table (v := fun i => ULift.up.{1,0} (o i)) (fun _ => .record _)
  let right := FormJob.table (v := fun j => ULift.up.{1,0} (o.symm j)) (fun _ => .record _)
  let p := left.pair right Prod.mk
  exact FormJob.pack (B := SmallBox (BinderOrder I)) p (fun a h => .up
    ⟨fun i => (a.1 i).down,fun j => (a.2 j).down,
      by subst a; exact o.left_inv,by subst a; exact o.right_inv⟩)

def saveOrders : {l : ℕ} → {P : Type} → (r : ScanRecipe Q l P) → (c : BinderFiles r) →
    FormJob (ULift.up.{1,0} c)
  | _,_,.read _,_ => .record (ULift.up.{1,0} ())
  | _,_,@ScanRecipe.combine _ _ _ _ _ _ src _,c =>
    (saveOrder c.1).pair
      (FormJob.table (v := fun j => ULift.up.{1,0} (c.2 j))
        (fun j => saveOrders (src j) (c.2 j)))
      (fun o r => ULift.up (o.down,fun j => (r j).down))
  | _,_,.any s,c => saveOrders s c
  | _,_,.around _ s,c => saveOrders s c
  | l,_,@ScanRecipe.split _ _ _ J _ _ src sub,c =>
    let _ : DecidableEq (Frozen J (dropSlots Q l) Q) := sameFrozen
    let u := (saveOrder c.1).pair (saveOrder c.2.1) Prod.mk
    let v := FormJob.table (v := fun j => ULift.up.{1,0} (c.2.2.1 j))
      (fun j => saveOrders (src j) (c.2.2.1 j))
    let w := FormJob.table (v := fun z a => ULift.up.{1,0} (c.2.2.2 z a))
      (fun z => FormJob.table (fun a => saveOrders (sub z a) (c.2.2.2 z a)))
    u.pair (v.pair w Prod.mk) fun a t =>
      ULift.up (a.1.down,a.2.down,(fun j => (t.1 j).down),fun z b => (t.2 z b).down)

theorem orders_finite (r : ScanRecipe Q l P) : Finite (BinderFiles r) := by
  classical
  induction r with
  | read => rw [BinderFiles]; infer_instance
  | any _ ih | around _ _ ih => exact ih
  | combine _ _ ih => rw [BinderFiles]; infer_instance
  | split _ _ a b => rw [BinderFiles]; infer_instance

noncomputable def ordersPrice (r : ScanRecipe Q l P) :=
  let _ : Finite (BinderFiles r) := orders_finite r
  let _ := Fintype.ofFinite (BinderFiles r)
  univ.sup fun c => (saveOrders r c).steps

theorem orders_price (r : ScanRecipe Q l P) (c : BinderFiles r) :
    (saveOrders r c).steps ≤ ordersPrice r := by
  let _ : Finite (BinderFiles r) := orders_finite r
  let _ := Fintype.ofFinite (BinderFiles r)
  exact le_sup (f := fun c => (saveOrders r c).steps) (mem_univ c)

end SparseFO
