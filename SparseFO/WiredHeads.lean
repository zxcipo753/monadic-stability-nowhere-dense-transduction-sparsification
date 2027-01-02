module
public import SparseFO.WiringPass

@[expose] public section
open Function Finset
namespace SparseFO
def loadOps (p : FormPass) : FormulaCode × ℕ :=
  let b := launchHead [] (installForm p.1,p.2)
  let q := b.1.out.reverse
  ((parseForms ⟨0,[],[]⟩ q).forms.headD (.eq 0 0),b.2 + 2*q.length + 1)

def loadingBound (p : FormPass) :=
  12 * programWork (installForm p.1,p.2) + 2*(packForms p.1).length + 1

theorem load_ops (p : FormPass) :
    (loadOps p).1 = installed p.1 ∧ (loadOps p).2 ≤ loadingBound p := by
  have a := launch_head [] (installForm p.1,p.2)
  have eq : tapeContents [] = fun _ => false := by funext i; simp [tapeContents]
  have b : (launchHead [] (installForm p.1,p.2)).1 =
      pulseRun (fun _ => false) blankBits (installForm p.1) := by
    rw [a.1,execute_bits,eq]
  have out : (launchHead [] (installForm p.1,p.2)).1.out.reverse = packForms p.1 := by
    have lit : RunBits (fun _ => false) ∘ bitLiteral = id :=
      funext fun i => (bit_literal _ i).1
    rw [b,installForm,blankBits,print_bits]
    simp [lit]
  refine ⟨?_,?_⟩
  · rw [loadOps,b]; rfl
  rw [loadOps]
  dsimp only
  rw [out,loadingBound]
  exact Nat.add_le_add (Nat.add_le_add a.2 le_rfl) le_rfl

variable {L : ℕ → Type} [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    (G : SchemeData L) [d : SchemeWiring G] (c : SymbolIndex L)

def testPass := wiringPass c (wireOK d.data) Empty.elim Empty.elim

def cellPass (z : OutputCell G) :=
  wiringPass c (wireCell d.data z) Empty.elim (fun i => ((generatedLayout G).pos i).val)

theorem test_pass :
    (loadOps (testPass G c)).1 = generatedCheck c G ∧
    (loadOps (testPass G c)).2 ≤ loadingBound (testPass G c) := by
  refine ⟨(load_ops _).1.trans ?_,(load_ops _).2⟩
  rw [testPass,wiring_pass]
  exact (trial_ops G c).1

omit [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)] in
theorem cell_pass (z : OutputCell G) :
    (loadOps (cellPass G c z)).1 = generatedCells c G (generatedLayout G) z ∧
    (loadOps (cellPass G c z)).2 ≤ loadingBound (cellPass G c z) := by
  refine ⟨(load_ops _).1.trans ?_,(load_ops _).2⟩
  rw [cellPass,wiring_pass]
  exact (cell_ops G c z).1

end SparseFO
