module
public import SparseFO.BitPorts

@[expose] public section
open Function Finset
namespace SparseFO

/-- The directory is a presence map. Color, edge and origin entries
are interpreted only at occupied addresses. -/
inductive PortBit {L : ℕ → Type} (G : SchemeData L) [SchemeWiring G] (m : ℕ) where
  | header : Bool → PortBit G m
  | present : Seat G m → PortBit G m
  | color : SchemeColors G → Seat G m → PortBit G m
  | link : Seat G m → Seat G m → PortBit G m
  | origin : Fin m → Seat G m → PortBit G m

variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    (G : SchemeData L) [SchemeWiring G] (c : SymbolIndex L) {m w : ℕ} (x : Fin m)

def portGate : PortBit G m → Circuit ℕ
  | .header b => bitLiteral b
  | .present i => seatGate G c x i
  | .color u i => colorGate G c x u i
  | .link i j => linkGate G c x i j
  | .origin y i => originGate G y i

variable [Fintype (L 0)] [Encodable (L 0)]

def portOrder (m k : ℕ) : List (PortBit G m) :=
  let l := allVertices G.labels (List.finRange (rowTotal G m))
  (List.replicate (k+1) (.header true) ++ [.header false]) ++
    l.map .present ++ (labelList G).flatMap (fun u => l.map (.color u)) ++
    l.flatMap (fun i => l.map (.link i)) ++ (List.finRange m).flatMap (fun y => l.map (.origin y))

omit [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] in
theorem port_order (k : ℕ) (i : PortBit G m) : i ∈ portOrder G m k := by
  have h := all_vertices (List.finRange (rowTotal G m)) List.mem_finRange (B := G.labels)
  cases i with
  | header b => cases b <;> simp [portOrder]
  | _ => simp [portOrder,List.mem_flatMap,h,label_list]

def portCountPlan (k : ℕ) :=
  let v := pageLimit (radixLimit G) (Fintype.card G.labels)
  let f := (LoopBound.fixed (labelList G).length).times v
  ((((LoopBound.fixed (k+2)).plus v).plus f).plus (v.times v)).plus (linearSlot.times v)

omit [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] in
theorem port_count_plan (m k : ℕ) :
    (portOrder G m k).length ≤ (portCountPlan G k).atSize m := by
  have p := (vertex_count (B := G.labels) (List.finRange (rowTotal G m))).trans
    (loops_plus (loops_times (by rw [List.length_finRange]; exact radix_limit G m)
      (loops_fixed _ _)) (loops_fixed _ _))
  simp only [portOrder,List.length_append,List.length_replicate,List.length_singleton,
    List.length_map,List.length_flatMap]
  refine loops_plus (loops_plus (loops_plus (loops_plus (loops_fixed _ _) p) ?_) ?_) ?_
  · exact (list_ceiling (labelList G) _ _ (fun _ => p)).trans
      (loops_times (loops_fixed _ _) le_rfl)
  · exact (list_ceiling _ _ _ (fun _ => p)).trans (loops_times p le_rfl)
  · exact (list_ceiling (List.finRange m) _ _ (fun _ => p)).trans (loops_times
      (by rw [List.length_finRange]; exact (Nat.le_succ _).trans (linear_slot _)) le_rfl)

omit [Encodable (L 0)] in
theorem gate_ceiling (a : Fits L w) (u : PortBit G m) :
    (bitCode (portGate G c x u)).length ≤
      (((keepPlan G c w).plus (cellPlan G c w)).plus (.fixed 4)).atSize m := by
  let b := (cellPlan G c w).atSize m
  let d := (keepPlan G c w).atSize m
  have atom (z i j) : (bitCode (cellGate G c x z i j)).length ≤ b := cell_plan G c x a z i j
  have lit (y) : (bitCode (bitLiteral y)).length ≤ 2 := (bit_literal (fun _ => false) y).2
  have seat (i) : (bitCode (keepGate G c x i)).length ≤ d := keep_plan G c x a i
  apply le_trans _ (loops_plus (loops_plus (le_refl d) (le_refl b)) (loops_fixed 4 m))
  have h (b' : Bool) := (lit b').trans (show 2 ≤ d+b+4 by omega)
  have g (z i j) := (atom z i j).trans (show b ≤ d+b+4 by omega)
  have f (i) := (seat i).trans (show d ≤ d+b+4 by omega)
  have one : (bitCode .truth).length ≤ d+b+4 := by change 1 ≤ _; omega
  have both (y z i j) :
      (bitCode (.both (bitLiteral y) (cellGate G c x z i j))).length ≤ d+b+4 := by
    rw [bitCode,List.length_append,List.length_append,List.length_singleton]
    have := atom z i j; have := lit y; omega
  cases u with
  | header => exact h _
  | present i => cases i <;> first | exact one | exact f _
  | color t i => cases t <;> cases i <;> simp only [portGate,colorGate] <;> first | exact one | exact h _ | exact g _ _ _
  | link i j => cases i <;> cases j <;> simp only [portGate,linkGate] <;> first | exact h _ | exact both _ _ _ _
  | origin y i => cases i <;> simp only [portGate,originGate] <;> exact h _

def pageProgram (k : ℕ) := printBits (portGate G c x) (portOrder G m k)

def pagePlan (w k : ℕ) := (portCountPlan G k).times
  ((((keepPlan G c w).plus (cellPlan G c w)).plus (.fixed 4)).plus (.fixed 1))

theorem page_plan (a : Fits L w) (k : ℕ) :
    (pageProgram G c x k).length ≤ (pagePlan G c w k).atSize m :=
  (print_length _ _ (gate_ceiling G c x a)).trans
    (loops_times (port_count_plan G m k) (loops_plus le_rfl (loops_fixed _ _)))

end SparseFO
