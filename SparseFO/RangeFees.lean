module
public import SparseFO.CostRows

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
section

variable {X : Type} {h : ℕ} {T : FeeTree X h}

theorem min_fee (g : ValidFees T) (o : ℕ) :
    (∃ i, o ≤ i ∧ i < o+2^h ∧ RootFee T = ReadFee T o i) ∧
    ∀ i, o ≤ i → i < o+2^h → Beats (RootFee T) (ReadFee T o i) := by
  induction T generalizing o with
  | tip k => exact ⟨⟨o,le_rfl,by simp,rfl⟩,fun _ _ _ => beats_self _⟩
  | @fork h d k l r ih jh =>
    obtain ⟨e,a,b⟩ := g
    subst k
    obtain ⟨⟨i,pi,qi,ei⟩,f⟩ := ih a o
    obtain ⟨⟨j,pj,qj,ej⟩,t⟩ := jh b (o+2^h)
    obtain ⟨u,v,w⟩ := cheaper_spec (RootFee l) (RootFee r)
    rw [pow_succ]
    constructor
    · rcases u with u|u
      · exact ⟨i,pi,by omega,by rw [RootFee,u,ReadFee,ite_eq_left qi,ei]⟩
      exact ⟨j,by omega,by omega,by rw [RootFee,u,ReadFee,ite_eq_right (not_lt.mpr pj),ej]⟩
    intro x px qx
    rw [RootFee,ReadFee]
    apply beats_raise
    split
    · exact beats_trans v (f x px (by omega))
    exact beats_trans w (t x (by omega) (by omega))

def RaiseFees (x : ℕ) : {h : ℕ} → FeeTree X h → FeeTree X h
  | _,.tip k => .tip (RaiseKey x k)
  | _,.fork d k l r => .fork (x+d) k l r

theorem read_raise (x : ℕ) (T : FeeTree X h) (o i : ℕ) :
    ReadFee (RaiseFees x T) o i = RaiseKey x (ReadFee T o i) := by
  cases T <;> simp [ReadFee,RaiseFees,raise_sum]

theorem valid_raise (x : ℕ) (g : ValidFees T) : ValidFees (RaiseFees x T) := by
  cases T <;> exact g

def Disable : {h : ℕ} → FeeTree X h → ℕ → ℕ → FeeTree X h
  | _,.tip _,_,_ => .tip none
  | _,@FeeTree.fork _ h d _ l r,o,j =>
    if j < o+2^h then PackFees d (Disable l o j) r
    else PackFees d l (Disable r (o+2^h) j)

theorem disable_valid (g : ValidFees T) (o j : ℕ) : ValidFees (Disable T o j) := by
  induction T generalizing o with
  | tip => trivial
  | fork d _ _ _ ih jh =>
    obtain ⟨_,a,b⟩ := g
    rw [Disable]; split
    · exact valid_pack _ (ih a _) b
    exact valid_pack _ a (jh b _)

theorem read_disable (T : FeeTree X h) (o i j : ℕ) (p : o ≤ i) (q : i < o+2^h)
    (u : o ≤ j) (v : j < o+2^h) :
    ReadFee (Disable T o j) o i = if i = j then none else ReadFee T o i := by
  induction T generalizing o with
  | tip =>
    rw [show i = j by simp at q v; omega,ite_eq_left rfl]
    rfl
  | @fork h d k l r ih jh =>
    rw [pow_succ] at q v
    rw [Disable,ReadFee]
    split
    · rename_i t
      rw [PackFees,ReadFee]
      split
      · rw [ih o p (by omega) u t]
        split <;> rfl
      rw [ite_eq_right (by omega : i ≠ j)]
    rename_i t
    rw [PackFees,ReadFee]
    split
    · rw [ite_eq_right (by omega : i ≠ j)]
    rw [jh (o+2^h) (by omega) (by omega) (by omega) (by omega)]
    split <;> rfl

end
end SparseFO
