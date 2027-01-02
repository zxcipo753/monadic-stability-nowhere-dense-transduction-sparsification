module
public import SparseFO.SeatFile

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} {G : SchemeData L} [SchemeWiring G] {m : ℕ}

def classifySteps (l : List (PageCell G m)) : PageCell G m → ℕ
  | (.link i j,_) => (seated i l).2 + (seated j l).2
  | (.color _ i,_) | (.origin _ i,_) => (seated i l).2
  | _ => 0

theorem classify_steps (l : List (PageCell G m)) (u : PageCell G m) :
    classifySteps l u ≤ 2*(l.length*(3*seatWidth G m+6)+1) := by
  rw [two_mul]
  rcases u with ⟨z,b⟩
  cases z with
  | link i j => exact Nat.add_le_add (seated_steps i l) (seated_steps j l)
  | color _ i | origin _ i => exact (seated_steps i l).trans (Nat.le_add_right _ _)
  | _ => exact Nat.zero_le _

section
variable [Fintype (L 0)] [Encodable (L 0)] (G : SchemeData L) [SchemeWiring G]

def packCharge (m k : ℕ) (s : List Bool) :=
  let l := pageCells G m k s
  let v := allVertices G.labels (List.finRange (rowTotal G m))
  let w := recordWidth (rowTotal G m) m (Fintype.card G.labels) (labelList G).length k
  (v.map fun i => (seated i l).2).sum + (l.map (classifySteps l)).sum +
    (v.length+l.length+1)*accessPrice l.length w

def packPlan (k : ℕ) :=
  let v := pageLimit (radixLimit G) (Fintype.card G.labels)
  let p := portCountPlan G k
  let w := widthPlan (radixLimit G) (Fintype.card G.labels) (labelList G).length k
  let b := ((radixLimit G).plus (.fixed (Fintype.card G.labels))).plus (.fixed 10)
  let u := (p.times (((LoopBound.fixed 3).times b).plus (.fixed 6))).plus (.fixed 1)
  ((v.times u).plus (p.times ((LoopBound.fixed 2).times u))).plus
    (((v.plus p).plus (.fixed 1)).times (accessPlan p w))

theorem pack_charge (m k : ℕ) (s : List Bool) :
    packCharge G m k s ≤ (packPlan G k).atSize m := by
  let l := pageCells G m k s
  have d : l.length ≤ (portCountPlan G k).atSize m := by
    rw [show l.length = min (portOrder G m k).length s.reverse.length by
      exact List.length_zip]
    exact (min_le_left _ _).trans (port_count_plan _ _ _)
  have r := radix_limit G m
  have p := (vertex_count (B := G.labels) (List.finRange (rowTotal G m))).trans
    (loops_plus (loops_times (by rw [List.length_finRange]; exact r) (loops_fixed _ _)) (loops_fixed _ _))
  have b := loops_plus (loops_plus r (loops_fixed (Fintype.card G.labels) m)) (loops_fixed 10 m)
  have u := loops_plus (loops_times d (loops_plus (loops_times (loops_fixed 3 m) b)
    (loops_fixed 6 m))) (loops_fixed 1 m)
  exact loops_plus (loops_plus ((list_ceiling _ _ _ (fun i => seated_steps i l)).trans
    (loops_times p u)) ((list_ceiling _ _ _ (classify_steps l)).trans
    (loops_times d (loops_times (loops_fixed _ _) u))))
    (loops_times (loops_plus (loops_plus p d) (loops_fixed _ _))
      (access_plan d (width_plan r _ _ _)))

end

end SparseFO
