module
public import SparseFO.MarkLocalization

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {P J : Type} {Q k i l h n : ℕ} {f : J → Ink P} {F : GTest P}

/-- Only the finite table of bits on removed vertices and the
position of the answer determine which child test to use. -/
structure QueryBank (f : J → Ink P) (F : GTest P) (Q k i : ℕ) where
  ask : Option (Fin k) → ReplyBits J k Q → GTest (Frozen J k Q)
  ok : ∀ z r, Budget (InputInk (Frozen J k Q)) Q (AtSlot z.isNone i) (ask z r)
  answers : ∀ z r B, frozenReplies f B Q = readReplies r →
    ∀ x, Full (ask z r) (residualCanvas f B Q) (fun _ => x) ↔
      F B.G B.part (fun _ => z.elim x B.gone)

theorem query_bank (b : Budget (InColumns f) Q {i} F) (k : ℕ) :
    Nonempty (QueryBank f F Q k i) := by
  have t (z : Option (Fin k)) (r : ReplyBits J k Q) :
      FrozenTest f (readReplies r) Q (AtSlot z.isNone i)
        (fun B a => F B.G B.part (restored B (fun _ => z) a)) := by
    have e : AtSlot z.isNone i = freeAfter (fun _ => z) {i} := by
      cases z <;> simp [AtSlot,freeAfter]
    rw [e]
    exact freeze_test _ b le_rfl _
  unfold FrozenTest at t
  choose T ok a using t
  exact ⟨T,ok,fun z r B eq x => a z r B eq (fun _ => x)⟩

abbrev ChildPrograms (n Q k : ℕ) (J : Type) :=
  Option (Fin k) → ReplyBits J k Q → MarkProgram n Q (Frozen J k Q)

def bankWork (p : ChildPrograms n Q k J) (m : ℕ) [Fintype J] :=
  ∑ z, ∑ r, arrayWork (p z r) m

def BankRun (A : QueryBank f F Q k i) (b : MarkBoard Q l h) (p : ChildPrograms b.n Q k J) :=
  ∀ z r, DeliversMark b (p z r) z.isNone (fun G x => Full (A.ask z r) G (fun _ => x))

theorem bank_run [Fintype J] (A : QueryBank f F Q k i) (s : ResolveLocal Q l h) :
    ∃ c, ∀ b : MarkBoard Q l h, ∃ p : ChildPrograms b.n Q k J,
      BankRun A b p ∧ bankWork p b.S.card ≤ c*(b.W 0+1) := by
  have t := fun z r => scan_formula s (A.ok z r)
  unfold Scannable ScanBound at t
  choose c u using t
  refine ⟨∑ z, ∑ r, c z r,fun b => ?_⟩
  choose p ok d using fun z r => u z r b
  refine ⟨p,ok,?_⟩
  rw [bankWork,sum_mul]
  apply sum_le_sum; intro z _
  rw [sum_mul]
  exact sum_le_sum fun r _ => d z r

end
end SparseFO
