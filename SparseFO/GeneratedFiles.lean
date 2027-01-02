module
public import SparseFO.InputPreparation

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] {m w : ℕ}
    [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    [Fintype (L 0)] [Encodable (L 0)]
    (c : SymbolIndex L) (a : Fits L w) (x : Fin m) (D : InputFamily L m)

def fileTrial (s : List Bool) (i : ℕ) :=
  let v := fromShelf (readerShelf L m) s
  (executeBits v (produceTest c a x i).1).stack.headD false

omit [Fintype (L 0)] [Encodable (L 0)] in
theorem file_trial (i : ℕ) : fileTrial c a x (sourceBits D) i = trialBit c x D a i := by
  rw [fileTrial,shelf_input,(produce_test c a x i).1]
  exact run_trial c a x D i

omit [Fintype (L 0)] [Encodable (L 0)] in
theorem file_halts {s : List Bool} (h : LegalSource L m s) :
    ∃ j, fileTrial c a x s j = true := by
  obtain ⟨R,rfl⟩ := h
  obtain ⟨j,t⟩ := trial_stop c x R a
  exact ⟨j,(file_trial c a x R j).trans t⟩

def fileIndex (s : List Bool) (h : LegalSource L m s) := Nat.find (file_halts c a x h)

omit [Fintype (L 0)] [Encodable (L 0)] in
theorem file_index : fileIndex c a x (sourceBits D) (legal_bits D) = stopBit c x D a := by
  exact le_antisymm (Nat.find_min' (file_halts c a x (legal_bits D))
    ((file_trial c a x D _).trans (Nat.find_spec (trial_stop c x D a))))
    (Nat.find_min' (trial_stop c x D a)
      ((file_trial c a x D _).symm.trans (Nat.find_spec (file_halts c a x (legal_bits D)))))

def filePage (s : List Bool) (i : ℕ) :=
  let v := fromShelf (readerShelf L m) s
  (executeBits v (producePage c x (UniversalSchedule a i) i).1).out

theorem file_page (i : ℕ) :
    PortReport (UniversalSchedule a i) c x D i (filePage c a x (sourceBits D) i) := by
  rw [filePage,shelf_input,(produce_page c a x (UniversalSchedule a i) i).1]
  exact run_page c a x D i

def pageVisits (m : ℕ) (s : List Bool) (i : ℕ) :=
  inputSetup c m + serialReading L m s + installedSteps c a i

def pageAllowance (i : ℕ) :=
  ((inputSetupPlan c w).plus (readerPlan L w)).plus (.fixed (installedLimit c a i))

omit [Encodable (L 0)] in
theorem page_visits (m : ℕ) (s : List Bool) (i : ℕ) :
    pageVisits c a m s i ≤ (pageAllowance c a i).atSize m :=
  loops_plus (loops_plus (input_setup c a m) (serial_reading a m s))
    ((install_limit _ _).trans (loops_fixed _ _))

def trialVisits (s : List Bool) (i : ℕ) :=
  pageVisits c a m s i + programWork (produceTest c a x i) + i + 1

def trialAllowance (i : ℕ) :=
  ((pageAllowance c a i).plus (testLimit c a i)).plus (.fixed (i+1))

def finalVisits (s : List Bool) (i : ℕ) :=
  pageVisits c a m s i + programWork (producePage c x (UniversalSchedule a i) i)

def finalAllowance (i : ℕ) :=
  (pageAllowance c a i).plus (outputLimit c (UniversalSchedule a i) w i)

omit [Encodable (L 0)] in
theorem trial_visits (s : List Bool) (i : ℕ) :
    trialVisits c a x s i ≤ (trialAllowance c a i).atSize m := by
  rw [trialVisits,Nat.add_assoc]
  exact loops_plus (loops_plus (page_visits _ _ _ _ _) (produce_test c a x i).2)
    (loops_fixed _ _)

theorem final_visits (s : List Bool) (i : ℕ) :
    finalVisits c a x s i ≤ (finalAllowance c a i).atSize m :=
  loops_plus (page_visits _ _ _ _ _) (produce_page c a x (UniversalSchedule a i) i).2

end SparseFO
