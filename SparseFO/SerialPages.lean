module
public import SparseFO.SerialPorts

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    (G : SchemeData L) [SchemeWiring G] (c : SymbolIndex L) {m w : ℕ} (x : Fin m)

def serialPortGate : PortBit G m → Circuit ℕ
  | .header b => bitLiteral b
  | .present i => serialSeatGate G c x i
  | .color u i => serialColorGate G c x u i
  | .link i j => serialLinkGate G c x i j
  | .origin y i => originGate G y i

variable [Fintype (L 0)] [Encodable (L 0)]

omit [Encodable (L 0)] in
theorem serial_gate_ceiling (a : Fits L w) (u : PortBit G m) :
    (bitCode (serialPortGate G c x u)).length ≤
      (((keepPlan G c w).plus (cellPlan G c w)).plus (.fixed 4)).atSize m := by
  let b := (cellPlan G c w).atSize m
  let d := (keepPlan G c w).atSize m
  have atom (z i j) : (bitCode (serialCellGate G c x z i j)).length ≤ b := serial_cell_plan G c x a z i j
  have lit (y) : (bitCode (bitLiteral y)).length ≤ 2 := (bit_literal (fun _ => false) y).2
  have seat (i) : (bitCode (serialKeepGate G c x i)).length ≤ d := serial_keep_plan G c x a i
  apply le_trans _ (loops_plus (loops_plus (le_refl d) (le_refl b)) (loops_fixed 4 m))
  have h (b' : Bool) := (lit b').trans (show 2 ≤ d+b+4 by omega)
  have g (z i j) := (atom z i j).trans (show b ≤ d+b+4 by omega)
  have f (i) := (seat i).trans (show d ≤ d+b+4 by omega)
  have one : (bitCode .truth).length ≤ d+b+4 := by change 1 ≤ _; omega
  have both (y z i j) :
      (bitCode (.both (bitLiteral y) (serialCellGate G c x z i j))).length ≤ d+b+4 := by
    rw [bitCode,List.length_append,List.length_append,List.length_singleton]
    have := atom z i j; have := lit y; omega
  cases u with
  | header => exact h _
  | present i => cases i <;> simp only [serialPortGate,serialSeatGate] <;> with_reducible first | exact one | exact f _
  | color t i => cases t <;> cases i <;> simp only [serialPortGate,serialColorGate] <;> with_reducible first | exact one | exact h _ | exact g _ _ _
  | link i j => cases i <;> cases j <;> simp only [serialPortGate,serialLinkGate] <;> with_reducible first | exact h _ | exact both _ _ _ _
  | origin y i => cases i <;> simp only [serialPortGate,originGate] <;> exact h _

def serialPageProgram (k : ℕ) := printBits (serialPortGate G c x) (portOrder G m k)

theorem serial_page_plan (a : Fits L w) (k : ℕ) :
    (serialPageProgram G c x k).length ≤ (pagePlan G c w k).atSize m :=
  (print_length _ _ (serial_gate_ceiling G c x a)).trans
    (loops_times (port_count_plan G m k) (loops_plus le_rfl (loops_fixed _ _)))

end SparseFO
