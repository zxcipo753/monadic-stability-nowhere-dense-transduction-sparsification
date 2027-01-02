module
public import SparseFO.UnrollCells

@[expose] public section
open Function Finset
namespace SparseFO
inductive GateJob {L : ℕ → Type} (G : SchemeData L) [SchemeWiring G] (m : ℕ) where
  | value : Bool → GateJob G m
  | keep : RowId G m → GateJob G m
  | cell : OutputCell G → RowId G m → RowId G m → GateJob G m
  | edge : Bool → OutputCell G → RowId G m → RowId G m → GateJob G m

variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] {m w : ℕ}
    (G : SchemeData L) [SchemeWiring G] (c : SymbolIndex L) (x : Fin m)

def describePort : PortBit G m → GateJob G m
  | .header b => .value b
  | .present .marker => .value true
  | .present (.base i) | .present (.left _ i) | .present (.right _ i) => .keep i
  | .color .base (.base _) | .color .marker .marker => .value true
  | .color (.left b) (.left d _) | .color (.right b) (.right d _) => .value (decide (b = d))
  | .color (.data u) (.base i) => .cell (.mark (rowsRadix G m i).1 u) i i
  | .color (.truth r) .marker =>
    let i := matrixIndex (rowsRadix G m) x
    .cell (.truth r) i i
  | .link (.base i) (.left _ j) | .link (.base i) (.right _ j)
  | .link (.left _ j) (.base i) | .link (.right _ j) (.base i) => .value (decide (i = j))
  | .link (.left b i) (.right d j) | .link (.right d j) (.left b i) =>
    .edge (decide (b = d)) (.edge (rowsRadix G m i).1 (rowsRadix G m j).1 b) i j
  | .origin y (.base i) => .value (decide (matrixIndex (rowsRadix G m) y = i))
  | _ => .value false

def unrollJob : GateJob G m → Request L m × ℕ
  | .value b => (reqLit b,0)
  | .keep i => unrollKeep G c x i
  | .cell z i j => unrollCell G c x z i j
  | .edge b z i j =>
    let u := unrollCell G c x z i j
    (.both (reqLit b) u.1,u.2)

def unrollPort (u : PortBit G m) :=
  let z := unrollJob G c x (describePort G x u)
  (z.1,z.2 + (rowCharge G m + 2*(rowTotal G m+Fintype.card G.labels+1)))

theorem unroll_port (u : PortBit G m) :
    (unrollPort G c x u).1 = reqPort G c x u := by
  cases u with
  | header => rfl
  | present i =>
    cases i <;> simp only [unrollPort,describePort,unrollJob,reqPort,reqSeat,
      unroll_keep]
    rfl
  | color t i => cases t <;> cases i <;>
      simp only [unrollPort,describePort,unrollJob,reqPort,reqColor,unroll_cell] <;> rfl
  | link i j => cases i <;> cases j <;>
      simp only [unrollPort,describePort,unrollJob,reqPort,reqLink,unroll_cell]
  | origin y i => cases i <;> rfl

variable [Fintype (L 0)]

def jobPlan (w : ℕ) :=
  let b := ((radixLimit G).plus (.fixed (Fintype.card G.labels))).plus (.fixed 1)
  ((priorPlan G c w).plus (rowFormPlan G c w)).plus
    ((rowChargePlan G).plus ((LoopBound.fixed 2).times b))

theorem job_plan (a : Fits L w) (u : PortBit G m) :
    (unrollPort G c x u).2 ≤ (jobPlan G c w).atSize m := by
  refine loops_plus ?_ (loops_plus (row_charge G m) (loops_times (loops_fixed _ _)
    (loops_plus (loops_plus (radix_limit G m) (loops_fixed _ _)) (loops_fixed _ _))))
  cases describePort G x u with
  | value => exact Nat.zero_le _
  | keep i =>
    exact (Nat.le_add_right _ _).trans
      (loops_plus (unroll_keep_cost G c x a i) (Nat.zero_le _))
  | cell z i j | edge _ z i j =>
    exact (Nat.le_add_left _ _).trans
      (loops_plus (Nat.zero_le _) (unroll_cell_cost G c x a z i j))

end SparseFO
