module
public import SparseFO.RangeFees

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
section

variable {X : Type} (f : ℕ → FeeKey X)

def BuildFees : (h : ℕ) → ℕ → FeeTree X h
  | 0,o => .tip (f o)
  | h+1,o => PackFees 0 (BuildFees h o) (BuildFees h (o+2^h))

theorem build_valid (h o : ℕ) : ValidFees (BuildFees f h o) := by
  induction h generalizing o with
  | zero => trivial
  | succ h ih => exact valid_pack _ (ih _) (ih _)

theorem read_build (h o i : ℕ) (p : o ≤ i) (q : i < o+2^h) :
    ReadFee (BuildFees f h o) o i = f i := by
  induction h generalizing o with
  | zero =>
    rw [show o = i by simp at q; omega]
    rfl
  | succ h ih =>
    have z : RaiseKey 0 (f i) = f i := by rcases f i with _|⟨a,b⟩ <;> rfl
    rw [pow_succ] at q
    rw [BuildFees,PackFees,ReadFee]
    split
    · rw [ih o p (by omega),z]
    rw [ih _ (by omega) (by omega),z]

end
end SparseFO
