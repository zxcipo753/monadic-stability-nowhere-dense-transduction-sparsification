module
public import SparseFO.UniformAnswers
public import SparseFO.TableCosts

@[expose] public section
open Function Finset
namespace SparseFO
noncomputable section
variable {n Q k : ℕ} {P : Type}

/-- The empty graph needs only a fixed bit. On a nonempty graph the
same tables answer every assignment and all tuples of length at most one. -/
def writeQuestion (p : GraphQuestion P k) (g : MarkProgram n Q P) :
    Built (MarkInput n P → (Fin k → Fin n) → Bool) :=
  if t : 0 < n then
    let b := prepareRows ⟨0,t⟩ g univ
    ⟨fun a => let col := b.out a
              fun y => col (if h : 0 < k then y ⟨0,h⟩ else ⟨0,t⟩), b.writes+1⟩
  else ⟨fun _ _ => emptyQuestion p,1⟩

theorem question_read (p : GraphQuestion P k) (g : MarkProgram n Q P) :
    (writeQuestion p g).out = readAll p g := by
  funext a
  simp only [writeQuestion,readAll]
  split
  · simp only [prepare_reads]
  rfl

theorem question_writes (p : GraphQuestion P k) {g : MarkProgram n Q P} {u}
    (h : FitsRows g univ u) :
    (writeQuestion p g).writes ≤ 8*(n+1)*arrayWork g n + 1 := by
  rw [writeQuestion]
  split
  next t =>
    have b := prepare_writes ⟨0,t⟩ h
    rw [card_univ,Fintype.card_fin] at b
    exact Nat.add_le_add_right b _
  exact Nat.le_add_left _ _

theorem question_space {δ C : ℝ} (d : 0 < δ) (p : GraphQuestion P k)
    {g : MarkProgram n Q P} {u} (h : FitsRows g univ u)
    (b : (arrayWork g n : ℝ) ≤ C*((n:ℝ)+1)^(1+δ)) :
    ((writeQuestion p g).writes:ℝ) ≤ (8*C+1)*((n:ℝ)+1)^(2+δ) := by
  apply (Nat.cast_le (α := ℝ)).mpr (question_writes p h) |>.trans
  push_cast
  rw [add_mul,one_mul]
  refine add_le_add ((mul_le_mul_of_nonneg_left b (by positivity)).trans ?_)
    (Real.one_le_rpow (by simp) (by positivity))
  rw [show (2:ℝ)+δ = 1+(1+δ) by ring,Real.rpow_add (by positivity) 1 (1+δ),Real.rpow_one]
  exact le_of_eq (by ring)

def indexedCharge (n w : ℕ) := w*BinaryLength n

theorem index_slack {ε C a : ℝ} (pos : 0 < ε) {w : ℕ}
    (h : (w:ℝ) ≤ C*((n:ℝ)+1)^(a+ε/2)) :
    (indexedCharge n w:ℝ) ≤ C*(1/(ε/2*Real.log 2)+1)*((n:ℝ)+1)^(a+ε) := by
  rw [indexedCharge,Nat.cast_mul]
  apply (mul_le_mul h (length_bound (half_pos pos) n) (by positivity)
    ((Nat.cast_nonneg w).trans h)).trans
  rw [show a+ε = a+ε/2+ε/2 by ring,Real.rpow_add (by positivity) (a+ε/2)]
  exact le_of_eq (by ring)

end
end SparseFO
