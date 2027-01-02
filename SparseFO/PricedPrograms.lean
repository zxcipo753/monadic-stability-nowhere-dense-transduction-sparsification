module
public import SparseFO.FetchCosts

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] {m w : ℕ}
    [Fintype (L 0)] [Encodable (L 0)] [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    (c : SymbolIndex L) (a : Fits L w) (x : Fin m) (s : List Bool)

def codeAllowance (i : ℕ) :=
  let G := UniversalSchedule a i
  i+1+seedLimit G c

def codePrice (i : ℕ) :=
  let G := UniversalSchedule a i
  i+1+seedCharge G c

def compiledTest (i : ℕ) :=
  launchHead (fromShelf (readerShelf L m) s) (fetchTest c x a i)

def compiledPage (i : ℕ) :=
  launchHead (fromShelf (readerShelf L m) s) (fetchProgram (UniversalSchedule a i) c x i)

def pricedTest (i : ℕ) :=
  codePrice c a i + (pageVisits c a m s i + (compiledTest c a x s i).2 + i + 1)

def pricedPage (i : ℕ) :=
  codePrice c a i + (pageVisits c a m s i + (compiledPage c a x s i).2)

omit [Fintype (SymbolSet L)] in
theorem code_price (i : ℕ) : codePrice c a i ≤ codeAllowance c a i :=
  Nat.add_le_add_left (seed_charge _ _) _

omit [Fintype (L 0)] [Encodable (L 0)] in
theorem compiled_test (i : ℕ) : compiledTest c a x s i = machineTest c a x s i := by
  rw [compiledTest,fetch_test]; rfl

theorem compiled_page (i : ℕ) : compiledPage c a x s i = machinePage c a x s i := by
  rw [compiledPage,fetch_program]; rfl

theorem priced_test (i : ℕ) :
    pricedTest c a x s i ≤ testBill c a x (codeAllowance c a) s i := by
  rw [pricedTest,compiled_test,testBill]
  exact Nat.add_le_add (code_price c a i) le_rfl

theorem priced_page (i : ℕ) :
    pricedPage c a x s i ≤ graphBill c a x (codeAllowance c a) s i := by
  rw [pricedPage,compiled_page,graphBill]
  exact Nat.add_le_add (code_price c a i) le_rfl

end SparseFO
