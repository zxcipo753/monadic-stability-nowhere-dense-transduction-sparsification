module
public import SparseFO.TwiceDecoded
public import SparseFO.CompiledEvaluator

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} {P Z : Type}

def EmittedTables (P Z : Type) (v : ℕ) (run : (P → Finset Z) → Bool × ℕ) :=
  ∃ (n : ℕ) (E : Fin n → Fin n → Prop) (s : Simple E)
    (I : Type) (q : GraphQuestion I 0) (marks : (P → Finset Z) → MarkInput n I),
    v = buildTime q s ∧ JustCopies marks ∧
    ∀ M, run M = (addressRun q s (marks M) Fin.elim0,assignmentTime q s (marks M))

def EmittedCalls (D : StructureOn L Z) (f : RealFO L P Empty) (A B : ℝ) :=
  ∃ (v : ℕ) (run : (P → Finset Z) → Bool × ℕ), EmittedTables P Z v run ∧ (v:ℝ) ≤ A ∧
    ∀ M, ((run M).1 = true ↔ RealSat D f M Empty.elim) ∧ ((run M).2:ℝ) ≤ B

def EmittedWindows (D : StructureOn L Z) (f : RealFO L P Empty) (A B : ℝ) :=
  ∃ (v : ℕ) (run : (P → Finset Z) → Bool × ℕ), EmittedTables P Z v run ∧ (v:ℝ) ≤ A ∧
    ∀ (n : ℕ) (W : RowTests n) (p : Fin n → Bool) (m : ℕ → ℕ → P → Finset Z),
      (∀ i j, RealSat D f (m i j) Empty.elim ↔ rowWindow W p i j = true) →
      let t := windowRun (fun i j => run (m i j)) (probeHeight n) 0
      t.1 = (discoverRows W p).1 ∧ (t.2:ℝ) ≤ (discoverRows W p).2*B

theorem emitted_windows {D : StructureOn L Z} {f : RealFO L P Empty} {A B : ℝ}
    (u : EmittedCalls D f A B) : EmittedWindows D f A B := by
  obtain ⟨v,run,impl,a,h⟩ := u
  exact ⟨v,run,impl,a,fun _ _ _ _ t =>
    window_run _ _ (fun i j => ⟨(h _).1.trans (t i j),(h _).2⟩) _ _⟩

end
end SparseFO
