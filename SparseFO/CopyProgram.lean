module
public import SparseFO.EndpointBits

@[expose] public section
open Function Finset
namespace SparseFO
variable {n m k : ℕ} {P I A : Type} [Fintype I] [Fintype A] [Encodable I] [Encodable A]

abbrev CopyProgram := List (List EndpointBit)

def paintProgram (p : BitStore) (l u : ℕ) (s : CopyProgram) : BitStore :=
  (s.map fun row => (row.map (EndpointBit.eval p l u)).toArray).toArray

def paintSteps (l u : ℕ) (s : CopyProgram) :=
  (s.map fun row => 1 + (row.map (EndpointBit.steps l u)).sum).sum

def printCopies (f : P ≃ Fin k) (c : P → Fin n → EndpointBit) : CopyProgram :=
  (List.finRange k).map fun i => (List.finRange n).map (c (f.symm i))

theorem paint_steps (f : P ≃ Fin k) (c : P → Fin n → EndpointBit) (l u : ℕ) :
    paintSteps l u (printCopies f c) ≤ k*(1+9*n) := by
  unfold paintSteps
  rw [printCopies,List.map_map]
  apply (linear_visits _ _ (1+9*n) ?_).trans (by rw [List.length_finRange,mul_comm])
  intro i
  simp only [comp_apply,List.map_map]
  exact Nat.add_le_add_left ((linear_visits _ _ 9 fun x => endpoint_steps l u _).trans
    (by rw [List.length_finRange])) _

theorem copies_program (f : P ≃ Fin k)
    {marks : (WindowLabels I A → Finset (Fin m)) → MarkInput n P}
    (h : JustCopies marks) :
    ∃ c : P → Fin n → EndpointBit,
      ∀ (p : BitStore) (a : A → Finset (Fin m)), SourceMarks p a → ∀ l u,
        paintProgram p l u (printCopies f c) = storeMarks f (marks (windowMarks l u a)) := by
  have pick (j : P) (i : Fin n) :
      ∃ r : EndpointBit, ∀ (p : BitStore) (a : A → Finset (Fin m)), SourceMarks p a → ∀ l u,
        r.eval p l u = marks (windowMarks l u a) j i := by
    rcases h j i with ⟨b,t⟩|⟨z,x,t⟩
    · exact ⟨.fixed b,fun _ _ _ _ _ => (t _).symm⟩
    exact ⟨endpoint z x,fun _ _ y l u =>
      Bool.eq_iff_iff.mpr ((endpoint_bit y l u z x).trans (t _).symm)⟩
  choose c g using pick
  refine ⟨c,?_⟩
  intro p a h l u
  simp only [paintProgram,printCopies,List.map_map,comp_def,g _ _ _ _ h,storeMarks]

end SparseFO
