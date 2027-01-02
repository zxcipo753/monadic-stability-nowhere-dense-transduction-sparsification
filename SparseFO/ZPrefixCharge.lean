module
public import SparseFO.ZRenderCharge

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (L 0)] [Encodable (L 0)] [Fintype (SymbolSet L)]
    [Encodable (Σ n, L n)] [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    (c : SymbolIndex L) {w : ℕ} (a : Fits L w) (setup : ℕ → ℕ) {m : ℕ}
    (x : Fin m) (D : WireFamily L m)

/-- Setup is the input-independent cost of generating the program and
its finite dictionaries for a given string. Count even the failed strings. -/
def prefixSetup (k : ℕ) := ∑ j ∈ range (k+1), (setup j + j + 1)

theorem prefix_setup {i k : ℕ} (h : i ≤ k) : prefixSetup setup i ≤ prefixSetup setup k :=
  sum_le_sum_of_subset (range_mono (Nat.succ_le_succ h))

abbrev codeIndex := tapeIndex (loadInput c x D) x c a

def bodyCharge (i : ℕ) :=
  loadCharge c x D + renderCharge (UniversalSchedule a i) c (loadInput c x D) x i

def bodyPlan (i : ℕ) :=
  (loadPlan c w).plus (renderPlan (UniversalSchedule a i) c i (recordsBound c w))

def fixedCharge (i : ℕ) := setup i+i+1 + bodyCharge c a x D i

def fixedPlan (i : ℕ) := (LoopBound.fixed (setup i+i+1)).plus (bodyPlan c a i)

def directCharge :=
  let i := codeIndex c a x D
  prefixSetup setup i + scanWork (loadInput c x D) x c a + bodyCharge c a x D i

def directPlan (k : ℕ) :=
  ((LoopBound.fixed (prefixSetup setup k)).plus (scanBudget c a k (recordsBound c w))).plus
    (LoopBound.join fun i : Fin (k+1) => bodyPlan c a i)

variable (R : InputFamily L m)

omit [Fintype (L 0)] [Encodable (L 0)] [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)] in
include a in
theorem loaded_space : tapeSpace (loadInput c x (sendInput R)) ≤ (recordsBound c w).atSize m := by
  rw [load_input]; exact records_bound c a _

theorem body_charge (i : ℕ) : bodyCharge c a x (sendInput R) i ≤ (bodyPlan c a i).atSize m :=
  loops_plus (load_charge c a x R) (render_charge _ _ _ _ _ _ (loaded_space c a x R))

theorem fixed_charge (i : ℕ) :
    fixedCharge c a setup x (sendInput R) i ≤ (fixedPlan c a setup i).atSize m :=
  loops_plus (loops_fixed _ _) (body_charge c a x R i)

omit [Fintype (L 0)] [Encodable (L 0)] in
theorem code_index : FirstPass (UniversalSchedule a) (inputFamily R) (codeIndex c a x (sendInput R)) := by
  have t := tape_success c a (loadInput c x (sendInput R)) x
  rwa [load_correct] at t

theorem direct_charge (k : ℕ) (p : PassesAt (UniversalSchedule a) (inputFamily R) k) :
    directCharge c a setup x (sendInput R) ≤ (directPlan c a setup k).atSize m := by
  have le := (code_index c a x R).2 k p
  exact loops_plus (loops_plus ((prefix_setup setup le).trans (loops_fixed _ _))
    (scan_work _ _ _ _ _ (loaded_space c a x R) le))
    (loops_join (fun i : Fin (k+1) => bodyPlan c a i) ⟨_,Nat.lt_succ_of_le le⟩
      (body_charge c a x R _))

end SparseFO
