module
public import SparseFO.OutputDesignation

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

/-- A pair of natural numbers bounds a block of loops by its coefficient
times one plus the input size raised to its exponent. -/
structure LoopBound where
  coeff : ℕ
  power : ℕ

def LoopBound.atSize (b : LoopBound) (n : ℕ) := b.coeff * (n+1)^b.power
def LoopBound.plus (a b : LoopBound) : LoopBound := ⟨a.coeff+b.coeff,max a.power b.power⟩
def LoopBound.times (a b : LoopBound) : LoopBound := ⟨a.coeff*b.coeff,a.power+b.power⟩
def LoopBound.fixed (k : ℕ) : LoopBound := ⟨k,0⟩

variable {x y n : ℕ} {a b : LoopBound}

theorem loops_plus (h : x ≤ a.atSize n) (g : y ≤ b.atSize n) : x+y ≤ (a.plus b).atSize n := by
  unfold LoopBound.atSize LoopBound.plus
  dsimp only
  rw [Nat.add_mul]
  exact Nat.add_le_add (h.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (le_max_left _ _))))
    (g.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _))))

theorem loops_times (h : x ≤ a.atSize n) (g : y ≤ b.atSize n) : x*y ≤ (a.times b).atSize n := by
  apply (Nat.mul_le_mul h g).trans
  simp only [LoopBound.atSize,LoopBound.times,pow_add]
  rw [mul_mul_mul_comm]
  
theorem loops_fixed (k n : ℕ) : k ≤ (LoopBound.fixed k).atSize n := by
  simp [LoopBound.fixed,LoopBound.atSize]

def LoopBound.join {I : Type} [Fintype I] (f : I → LoopBound) :=
  LoopBound.mk (univ.sup fun i => (f i).coeff) (univ.sup fun i => (f i).power)

theorem loops_join {I : Type} [Fintype I] (f : I → LoopBound) (i : I)
    (h : x ≤ (f i).atSize n) : x ≤ (LoopBound.join f).atSize n := by
  apply h.trans
  exact Nat.mul_le_mul (le_sup (f := fun i => (f i).coeff) (mem_univ i))
    (Nat.pow_le_pow_right (Nat.succ_pos _) (le_sup (f := fun i => (f i).power) (mem_univ i)))

variable {I A X : Type} [Fintype I] [Fintype A] [DecidableEq A] (H : FiniteTable X)

def CandidateBound (I A : Type) [Fintype I] [Fintype A] : LoopBound := ⟨Fintype.card I,Fintype.card A⟩

omit [DecidableEq A] in
theorem row_budget (e : CandidateOrder I A X n) : n ≤ (CandidateBound I A).atSize H.data.length := by
  classical
  let _ : Fintype X := ⟨H.data.toFinset,by simpa using H.complete⟩
  have t : Fintype.card X = H.data.length := by
    change H.data.toFinset.card = _
    exact List.toFinset_card_of_nodup H.nodup
  have u := Fintype.card_congr e
  rw [Fintype.card_fin,Fintype.card_prod,Fintype.card_fun,t] at u
  rw [u]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)

end
end SparseFO
