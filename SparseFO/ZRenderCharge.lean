module
public import SparseFO.ZFileBudget

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (L 0)] [Encodable (L 0)] (G : SchemeData L) [SchemeWiring G]
    (c : SymbolIndex L) {m : ℕ} (s : InputTape m) (x : Fin m) (i : ℕ)

/-- Charge an outward and return pass over a rectangular store, with
one unary comparison for each of the two endpoints on every visit. -/
def accessPrice (cells width : ℕ) := (cells+1)*(8*width)

def accessPlan (p d : LoopBound) := (p.plus (.fixed 1)).times ((LoopBound.fixed 8).times d)

theorem access_plan {v b : ℕ} {p d : LoopBound} (h : v ≤ p.atSize m) (g : b ≤ d.atSize m) :
    accessPrice v b ≤ (accessPlan p d).atSize m :=
  loops_times (loops_plus h (loops_fixed _ _)) (loops_times (loops_fixed _ _) g)

/-- Dynamic charges start with the translated tables. The code generator
runs separately. Each cell gets a fresh argument vector; after storage,
lookups in the compacting pass and the file writer use sequential scans. -/
def renderCharge :=
  let r := rowTotal G m
  let b := Fintype.card G.labels
  let u := (labelList G).length
  let d := 2*Fintype.card G.slots+3
  let width := recordWidth r m b u i
  let cost := matrixWork s x c G (rowsRadix G m)
  let writes := postSlots r m (writeCount (emitFile G c s x i))
  let per := d*digitPrice (r+m) + accessPrice (cost+writes) width
  (cost+writes)*per

def renderPlan (T : LoopBound) :=
  let r := radixLimit G
  let b := Fintype.card G.labels
  let u := (labelList G).length
  let d := LoopBound.fixed (2*Fintype.card G.slots+3)
  let width := widthPlan r b u i
  let cost := matrixBudget c G T
  let writes := postPlan r (filePlan i r b u)
  let per := (d.times (digitPriceBound (r.plus linearSlot))).plus (accessPlan (cost.plus writes) width)
  (cost.plus writes).times per

theorem render_charge (T : LoopBound) (h : tapeSpace s ≤ T.atSize m) :
    renderCharge G c s x i ≤ (renderPlan G c i T).atSize m := by
  have n := radix_limit G m
  have t := loops_plus (matrix_work s x c G (rowsRadix G m) T h)
    (post_plan n (file_bound G c s x i))
  exact loops_times t (loops_plus (loops_times (loops_fixed _ _)
    (digit_price (loops_plus n ((Nat.le_succ _).trans (linear_slot m)))))
    (access_plan t (width_plan n _ _ _)))

end SparseFO
