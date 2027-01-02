module
public import SparseFO.Press

@[expose] public section
open Function Finset
namespace SparseFO
universe u

variable {n : ℕ} {A : Type u}

/-- Big steps of the read/write machine. A completed job returns the
value in its last register. A command selects exactly one continuation. -/
inductive PressRun : Press n A → ℕ → A → Prop where
  | done (x : A) : PressRun (.endJob x) 0 x
  | step {X : Type} (op : PressOp n X) {f : X → Press n A} {t : ℕ} {y : A}
      (next : PressRun (f op.read) t y) : PressRun (.issue op f) (op.price+t) y

theorem press_run (a : Press n A) : PressRun a a.cost a.out := by
  induction a with
  | endJob x => exact .done x
  | issue op f ih => exact .step op (ih op.read)

theorem press_exact {a : Press n A} {t : ℕ} {y : A} (h : PressRun a t y) :
    t = a.cost ∧ y = a.out := by
  induction h with
  | done => exact ⟨rfl,rfl⟩
  | step op _ ih => exact ⟨congrArg (op.price + ·) ih.1,ih.2⟩

/-- Load a mask from the indicated row, retaining each successful
index. The range scan order is also the port numbering order. -/
def selectNames {X : Type} (test : X → Press n Bool) : List X → Press n (List X)
  | [] => deposit []
  | i::l => (test i).join (selectNames test l) fun b s => if b then i::s else s

theorem select_names {X : Type} (test : X → Press n Bool) (l : List X) :
    (selectNames test l).out = l.filter (fun i => (test i).out) ∧
    (selectNames test l).cost = (l.map fun i => (test i).cost+1).sum + 1 := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l h =>
    rw [selectNames,join_result,join_cost,h.1,h.2,List.filter_cons,List.map_cons,List.sum_cons]
    exact ⟨rfl,by omega⟩

def unpackMask (n : ℕ) (d : BitStore) :=
  selectNames (fun i : Fin n => readOp (n := n) (.bit d 0 i.val)) (List.finRange n)

theorem unpack_mask (n : ℕ) (d : BitStore) :
    (unpackMask n d).out = (List.finRange n).filter (fun i => readStore d 0 i.val) ∧
    (unpackMask n d).cost = 2*n+1 := by
  simp only [unpackMask,(select_names _ _).1,(select_names _ _).2,op_read,op_cost,
    PressOp.read,PressOp.price]
  simp [mul_comm]

def scanLive (n : ℕ) (d : BitStore) :=
  (unpackMask n d).thenDo fun l => deposit (!l.isEmpty)

theorem scan_live (n : ℕ) (d : BitStore) :
    (scanLive n d).out = readLive n d ∧ (scanLive n d).cost = 2*n+2 := by
  rw [scanLive,press_result,put_read,press_cost,put_cost,(unpack_mask n d).1,(unpack_mask n d).2]
  refine ⟨Bool.eq_iff_iff.mpr ?_,rfl⟩
  simp [readLive]

end SparseFO
