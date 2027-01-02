module
public import SparseFO.BitPages

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    (G : SchemeData L) [SchemeWiring G] (c : SymbolIndex L) {m w : ℕ}
    (x : Fin m) (D : InputFamily L m) [Fintype (L 0)] [Encodable (L 0)]

def PortReport (k : ℕ) (out : List Bool) :=
  let t := loadInput c x (sendInput D)
  let H := portHost G c t x
  ∃ b : PortBit G m → Bool,
    out = ((portOrder G m k).map b).reverse ∧
    (∀ u, u ∈ portOrder G m k) ∧
    (∀ z, b (.header z) = z) ∧
    (∀ i, b (.present i) = true ↔ ∃ j : ActiveSeat G c x D, liftSeat j = i) ∧
    (∀ u (i : ActiveSeat G c x D), b (.color u (liftSeat i)) = true ↔ H.unary u i) ∧
    (∀ i j : ActiveSeat G c x D,
      b (.link (liftSeat i) (liftSeat j)) = true ↔ H.binary () i j) ∧
    ∀ y (i : ActiveSeat G c x D), b (.origin y (liftSeat i)) = true ↔ portPoint G c t x y = i

def blankBits : BitState := ⟨0,[],[]⟩

theorem page_run (a : Fits L w) (k : ℕ) :
    let p := pageProgram G c x k
    let f := pulseRun (bitInput D) blankBits p
    f.head = 0 ∧ f.stack = [] ∧ PortReport G c x D k f.out ∧
      p.length ≤ (pagePlan G c w k).atSize m := by
  dsimp only [pageProgram,blankBits]
  rw [print_bits,List.append_nil]
  exact ⟨rfl,rfl,⟨_,rfl,port_order G k,fun z => (bit_literal _ _).1,seat_gate G c x D,
    color_gate G c x D,link_gate G c x D,origin_gate G c x D⟩,page_plan G c x a k⟩

section
variable [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)] (a : Fits L w)

def trialCode (j : ℕ) := bitCode (formulaGate c x (generatedPrefix c a j) [])

def trialBit (j : ℕ) :=
  (pulseRun (bitInput D) blankBits (trialCode c x a j)).stack.headD false

omit [Fintype (L 0)] [Encodable (L 0)] in
theorem trial_bit (j : ℕ) :
    trialBit c x D a j = true ↔ PassesAt (UniversalSchedule a) (inputFamily D) j := by
  rw [trialBit,trialCode,blankBits,bit_code,formula_gate,List.headD_cons,generated_check,load_correct]

omit [Fintype (L 0)] [Encodable (L 0)] in
theorem trial_stop : ∃ i, trialBit c x D a i = true :=
  ⟨_,(trial_bit c x D a _).mpr (code_index c a x D).1⟩

def stopBit := Nat.find (trial_stop c x D a)

omit [Fintype (L 0)] [Encodable (L 0)] in
theorem trial_first : stopBit c x D a = codeIndex c a x (sendInput D) := by
  have e := code_index c a x D
  exact le_antisymm (Nat.find_min' (trial_stop c x D a) ((trial_bit c x D a _).mpr e.1))
    (e.2 _ ((trial_bit c x D a _).mp (Nat.find_spec (trial_stop c x D a))))

def scanPulses := ∑ j ∈ range (stopBit c x D a+1), ((trialCode c x a j).length+1)

def trialPlan (k : ℕ) := (LoopBound.fixed (k+1)).times (LoopBound.join fun j : Fin (k+1) =>
  (formulaPlan L w (generatedPrefix c a j)).plus (.fixed 1))

omit [Fintype (L 0)] [Encodable (L 0)] in
theorem trial_plan {k : ℕ} (p : PassesAt (UniversalSchedule a) (inputFamily D) k) :
    scanPulses c x D a ≤ (trialPlan c a k).atSize m := by
  have le : stopBit c x D a ≤ k := Nat.find_min' (trial_stop c x D a) ((trial_bit c x D a _).mpr p)
  let b := fun j : Fin (k+1) => (formulaPlan L w (generatedPrefix c a j)).plus (.fixed 1)
  have t (j) (h : j ∈ range (stopBit c x D a+1)) :
      (trialCode c x a j).length+1 ≤ (LoopBound.join b).atSize m :=
    loops_join b ⟨j,lt_of_lt_of_le (mem_range.mp h) (Nat.succ_le_succ le)⟩
      (loops_plus (formula_plan c x a _ _) (loops_fixed 1 m))
  refine (sum_le_sum t).trans ?_
  rw [sum_const,card_range,smul_eq_mul]
  exact loops_times ((Nat.succ_le_succ le).trans (loops_fixed _ _)) le_rfl

def searchPlan (k : ℕ) := (trialPlan c a k).plus (LoopBound.join fun i : Fin (k+1) =>
  pagePlan (UniversalSchedule a i) c w i)

def PageResult (j : ℕ) :=
  (pulseRun (bitInput D) blankBits (pageProgram (UniversalSchedule a j) c x j)).out

def SearchPulses :=
  let j := stopBit c x D a
  scanPulses c x D a + (pageProgram (UniversalSchedule a j) c x j).length

theorem search_pulses {k : ℕ} (p : PassesAt (UniversalSchedule a) (inputFamily D) k) :
    let j := stopBit c x D a
    FirstPass (UniversalSchedule a) (inputFamily D) j ∧
      PortReport (UniversalSchedule a j) c x D j (PageResult c x D a j) ∧
      SearchPulses c x D a ≤ (searchPlan c a k).atSize m := by
  have h : FirstPass (UniversalSchedule a) (inputFamily D) (stopBit c x D a) := by
    rw [trial_first]; exact code_index c a x D
  have g := (page_run (UniversalSchedule a (stopBit c x D a)) c x D a (stopBit c x D a)).2.2
  exact ⟨h,g.1,loops_plus (trial_plan c x D a p)
    (loops_join (fun i : Fin (k+1) => pagePlan (UniversalSchedule a i) c w i)
      ⟨_,Nat.lt_succ_of_le (h.2 k p)⟩ g.2)⟩

end
end SparseFO
