module
public import SparseFO.ZEmit

@[expose] public section
open Function Finset
namespace SparseFO
variable {n m : ℕ} {B U N Y : Type} [Fintype B] [Encodable B]
  [DecidableEq Y] [DecidableEq B] (T : BitTables U B N Y) (k : ℕ) (l : List Y)
  (tags : List (Tag U B N)) (point : Fin m → Vertex B Y)

def writeCount (f : GraphFile B U N Y m) :=
  f.index+1 + f.vertices.length + (f.colors.length + f.links.length) + f.designated.length

theorem write_count :
    let v := (allVertices B l).length
    writeCount (writeFile T k l tags point) ≤ k+1+v+(tags.length*v+v*v)+m := by
  simp only [writeCount,writeFile,List.length_ofFn,List.length_flatMap,List.length_map]
  simp

def pageLimit (r : LoopBound) (b : ℕ) := (r.times (.fixed (1+2*b))).plus (.fixed 1)

def filePlan (k : ℕ) (r : LoopBound) (b u : ℕ) :=
  let v := pageLimit r b
  (((LoopBound.fixed (k+2)).plus v).plus (((LoopBound.fixed u).times v).plus (v.times v))).plus
    linearSlot

theorem write_plan {r : LoopBound} (h : l.length ≤ r.atSize m) (i : ℕ) :
    writeCount (writeFile T (i+1) l tags point) ≤
      (filePlan i r (Fintype.card B) tags.length).atSize m := by
  have u : (allVertices B l).length ≤ (pageLimit r (Fintype.card B)).atSize m :=
    (vertex_count l).trans (loops_plus (loops_times h (loops_fixed _ _)) (loops_fixed _ _))
  apply (write_count T _ l tags point).trans
  exact loops_plus (loops_plus (loops_plus (loops_fixed _ _) u)
    (loops_plus (loops_times (loops_fixed _ _) u) (loops_times u u)))
    ((Nat.le_succ _).trans (linear_slot m))

variable {L : ℕ → Type} [Fintype (L 0)] [Encodable (L 0)] (G : SchemeData L) [SchemeWiring G]
    (c : SymbolIndex L) (s : InputTape m) (x : Fin m) (i : ℕ)

abbrev radixLimit (G : SchemeData L) [SchemeWiring G] := CandidateBound G.tags G.slots

omit [Fintype (L 0)] [Encodable (L 0)] in
theorem radix_limit (G : SchemeData L) [SchemeWiring G] (m : ℕ) :
    rowTotal G m ≤ (radixLimit G).atSize m :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)

theorem file_bound : writeCount (emitFile G c s x i) ≤
    (filePlan i (radixLimit G) (Fintype.card G.labels) (labelList G).length).atSize m :=
  write_plan _ _ _ _ ((directory_rows _).2.2.trans (radix_limit G m)) _

/-- Space for a single header or unary address. The address contains
both endpoints, the port, the description index and the color number. -/
def recordWidth (n m b u i : ℕ) := 16*(n+m+(b+u+i+2))

def widthPlan (r : LoopBound) (b u i : ℕ) :=
  (LoopBound.fixed 16).times ((r.plus linearSlot).plus (.fixed (b+u+i+2)))

theorem width_plan {r : LoopBound} (h : n ≤ r.atSize m) (b u i : ℕ) :
    recordWidth n m b u i ≤ (widthPlan r b u i).atSize m :=
  loops_times (loops_fixed _ _) (loops_plus (loops_plus h ((Nat.le_succ _).trans (linear_slot m)))
    (loops_fixed _ _))

/-- Row generation, one live cell and all possible earlier comparisons
per row, designation ranks, and directory writes. -/
def postSlots (n m f : ℕ) := (n+1)*(n+1) + (m+1) + f

def postPlan (r f : LoopBound) :=
  let z := r.plus (.fixed 1)
  ((z.times z).plus linearSlot).plus f

theorem post_plan {r f : LoopBound} {y : ℕ} (h : n ≤ r.atSize m) (u : y ≤ f.atSize m) :
    postSlots n m y ≤ (postPlan r f).atSize m :=
  let b := loops_plus h (loops_fixed 1 m)
  loops_plus (loops_plus (loops_times b b) (linear_slot _)) u

end SparseFO
