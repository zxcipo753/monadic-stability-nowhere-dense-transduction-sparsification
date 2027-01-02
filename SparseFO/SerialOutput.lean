module
public import SparseFO.SerialPages

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    (G : SchemeData L) [SchemeWiring G] (c : SymbolIndex L) {m w : ℕ}
    (x : Fin m) (D : InputFamily L m) [Fintype (L 0)] [Encodable (L 0)]

theorem serial_page_run (a : Fits L w) (k : ℕ) :
    let p := serialPageProgram G c x k
    let f := pulseRun (serialInput D) blankBits p
    f.head = 0 ∧ f.stack = [] ∧ PortReport G c x D k f.out ∧
      p.length ≤ (pagePlan G c w k).atSize m := by
  dsimp only [serialPageProgram,blankBits]
  rw [print_bits,List.append_nil]
  exact ⟨rfl,rfl,⟨_,rfl,port_order G k,fun z => (bit_literal _ _).1,serial_seat_gate G c x D,
    serial_color_gate G c x D,serial_link_gate G c x D,serial_origin_gate G c x D⟩,serial_page_plan G c x a k⟩

end SparseFO
