module
public import SparseFO.LookupForms

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] {m w : ℕ}
    [Fintype (L 0)] [Encodable (L 0)] (G : SchemeData L) [SchemeWiring G]
    (c : SymbolIndex L) (x : Fin m)

def fetchCell (z : OutputCell G) (i j : RowId G m) :=
  let g := unrollForm c x ((fetchFormula G c z).1)
      (Arguments (generatedLayout G) (rowsRadix G m i).2 (rowsRadix G m j).2)
  (g.1,g.2 + rowCharge G m)

def fetchEarlier (i j : RowId G m) :=
  let g := fetchCell G c x (.same (rowsRadix G m j).1 (rowsRadix G m i).1) j i
  (Circuit.both (reqLit (decide (j < i))) g.1,g.2 + 2*(rowTotal G m+1))

def fetchKeep (i : RowId G m) :=
  let v := fetchCell G c x (.live (rowsRadix G m i).1) i i
  let h := unrollAny (fetchEarlier G c x i) (List.finRange (rowTotal G m))
  (Circuit.both v.1 (.neg h.1),v.2+h.2)

def fetchJob : GateJob G m → Request L m × ℕ
  | .value b => (reqLit b,0)
  | .keep i => fetchKeep G c x i
  | .cell z i j => fetchCell G c x z i j
  | .edge b z i j =>
    let u := fetchCell G c x z i j
    (.both (reqLit b) u.1,u.2)

def fetchPort (u : PortBit G m) :=
  let z := fetchJob G c x (describePort G x u)
  (z.1,z.2 + (rowCharge G m + 2*(rowTotal G m+Fintype.card G.labels+1)))

def fetchProgram (i : ℕ) := emitJobs (fetchPort G c x) (portOrder G m i)

theorem fetch_cell (z : OutputCell G) (i j : RowId G m) :
    fetchCell G c x z i j = unrollCell G c x z i j := by
  rw [fetchCell,(fetch_formula G c z).1]
  rfl

theorem fetch_job (u : GateJob G m) :
    fetchJob G c x u = unrollJob G c x u := by
  cases u with
  | value => rfl
  | keep i =>
    have h : fetchEarlier G c x i = unrollEarlier G c x i := by
      funext j; rw [fetchEarlier,unrollEarlier,fetch_cell]
    simp only [fetchJob,unrollJob,fetchKeep,unrollKeep,h,fetch_cell]
  | cell => exact fetch_cell _ _ _ _ _ _
  | edge => simp only [fetchJob,unrollJob,fetch_cell]

theorem fetch_program (i : ℕ) : fetchProgram G c x i = producePage c x G i := by
  have h : fetchPort G c x = unrollPort G c x := by
    funext u
    rw [fetchPort,unrollPort,fetch_job]
  rw [fetchProgram,h]
  rfl

variable [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)] (a : Fits L w)

def fetchTest (i : ℕ) :=
  let g := unrollForm c x (loadOps (testPass (UniversalSchedule a i) c)).1 []
  let t := emitGate g.1 []
  (t.1,g.2+t.2)

omit [Fintype (L 0)] [Encodable (L 0)] in
theorem fetch_test (i : ℕ) : fetchTest c x a i = produceTest c a x i := by
  rw [fetchTest,produceTest,(test_pass _ _).1,(trial_ops _ _).1]

end SparseFO
