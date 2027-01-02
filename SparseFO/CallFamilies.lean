module
public import SparseFO.GeneralCalls

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} {P I : Type} {K : Structures L} {w m : ℕ}

abbrev Channel (P : Type) (m : ℕ) := (P → Finset (Fin m)) → Bool × ℕ

def Responds (D : StructureOn L (Fin m)) (p : I → RealFO L P Empty)
    (r : I → Channel P m) (B : ℝ) :=
  ∀ i M, ((r i M).1 = true ↔ RealSat D (p i) M Empty.elim) ∧ ((r i M).2:ℝ) ≤ B

def Installations [Fintype I] (D : StructureOn L (Fin m)) (p : I → RealFO L P Empty)
    (v : ℕ) (r : I → Channel P m) :=
  ∃ z : I → ℕ, v = ∑ i, z i ∧ ∀ i, EmittedTables P (Fin m) (z i) (r i) ∧
    ∀ M, (r i M).1 = true ↔ RealSat D (p i) M Empty.elim

variable [Fintype I] [Fintype (PositiveSymbols L)] [∀ n, Countable (L n)]
    [Finite (L 0)] [Finite (Σ n, L n)] [Encodable (Σ n, L n)] [Encodable (PositiveSymbols L)]

theorem family_calls (a : Fits L w) (fin : ∀ X D, K X D → Finite X) (low : HalfStable K)
    (p : I → RealFO L P Empty) {ε : ℝ} (pos : 0 < ε) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ m (_x : Fin m) (D : StructureOn L (Fin m)), PiecesOf K _ D →
      ∃ (v : ℕ) (r : I → Channel P m), Installations D p v r ∧
        (v:ℝ) ≤ A*((m:ℝ)+2)^(2+ε) ∧ Responds D p r (B*((m:ℝ)+2)^(1+ε)) := by
  choose A B ca cb get using fun i => nonempty_calls a fin low (p i) pos
  refine ⟨∑ i, A i,∑ i, B i,sum_nonneg (fun i _ => ca i),sum_nonneg (fun i _ => cb i),?_⟩
  intro n x D mem
  have s := fun i => get i n x D mem
  unfold EmittedCalls at s
  choose z f h c g using s
  refine ⟨∑ i, z i,f,⟨z,rfl,fun i => ⟨h i,fun M => (g i M).1⟩⟩,?_,?_⟩
  · rw [Nat.cast_sum,sum_mul]
    exact sum_le_sum fun i _ => c i
  intro i M
  exact ⟨(g i M).1,(g i M).2.trans (mul_le_mul_of_nonneg_right
    (single_le_sum (f := B) (fun j _ => cb j) (mem_univ i)) (by positivity))⟩

end
end SparseFO
