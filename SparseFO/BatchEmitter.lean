module
public import SparseFO.GateEmitter

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] {m w : ℕ}
    {α : Type}

def emitBatch (g : α → Request L m) : List α → List Pulse × ℕ
  | [] => ([],0)
  | i::l =>
    let r := emitBatch g l
    let u := emitGate (g i) (.emit::r.1)
    (u.1,u.2 + r.2 + 3)

theorem emit_batch (a : Fits L w) (g : α → Request L m) (l : List α) :
    let p := printBits (fun i => wireDown (g i)) l
    (emitBatch g l).1 = p ∧ (emitBatch g l).2 ≤ (gateFactor L w).atSize m * p.length := by
  have low : 3 ≤ (gateFactor L w).atSize m :=
    le_trans (show 3 ≤ ((locateLimit L w).plus (trackLimit L w)).atSize m + 6 by omega)
      (loops_plus le_rfl (loops_fixed _ _))
  induction l with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons i l ih =>
    obtain ⟨e,h⟩ := emit_gate a (g i) (.emit::(emitBatch g l).1)
    dsimp only [emitBatch,printBits,List.flatMap_cons] at ih ⊢
    rw [e,List.flatMap_cons]
    constructor
    · rw [ih.1,List.append_assoc,List.singleton_append]
    rw [List.length_append,List.length_append,List.length_singleton,Nat.mul_add,Nat.mul_add,
      Nat.mul_one]
    omega

def buildFactor (L : ℕ → Type) [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] (w : ℕ) :=
  (gateFactor L w).plus (.fixed 16)

def programWork (p : List Pulse × ℕ) := p.2 + controlSteps p.1

theorem program_work (p : List Pulse × ℕ) {b : LoopBound}
    (h : p.2 ≤ (gateFactor L w).atSize m * p.1.length)
    (g : p.1.length ≤ b.atSize m) :
    programWork p ≤ ((buildFactor L w).times b).atSize m := by
  apply le_trans _ (loops_times (loops_plus (le_refl ((gateFactor L w).atSize m))
    (loops_fixed 16 m)) g)
  rw [Nat.add_mul]
  exact Nat.add_le_add h (control_steps _)

end SparseFO
