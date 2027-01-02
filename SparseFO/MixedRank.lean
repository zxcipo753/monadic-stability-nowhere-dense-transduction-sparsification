module
public import SparseFO.MixedPromotions
import all SparseFO.Role

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {I : Type} {X : I → Type} [DecidableEq I] {R : Matrix X}
  {k L : ℕ} {s : Finset I} {i : I}

theorem push_decision_tree {U V Y Z : Type} {D : U → V → Prop} {E : Y → Z → Prop}
    (f : U → Y) (g : V → Z) (e : ∀ x y, D x y = E (f x) (g y))
    {d : ℕ} {S : U → Prop} {T : Y → Prop} (h : Tree D d S) (sub : ∀ x, S x → T (f x)) :
    Tree E d T := by
  induction d generalizing S T with
  | zero =>
    obtain ⟨x,t⟩ := h
    exact ⟨_,sub x t⟩
  | succ d ih =>
    obtain ⟨y,l,r⟩ := h
    exact ⟨g y,ih l (fun x a => ⟨sub x a.1,(e x y) ▸ a.2⟩),
      ih r (fun x a => ⟨sub x a.1,fun b => a.2 ((e x y).symm ▸ b)⟩)⟩

def OldPart (h : i ∉ s) : MixedRole R k L s i → X i
  | .original _ w => w
  | .profile t _ => (h t).elim

def ProfilePart (h : i ∈ s) : MixedRole R k L s i → ProfileSort R i k L
  | .original t _ => (t h).elim
  | .profile _ w => w

def RanksBelow (R : Matrix X) (d : I → ℕ) :=
  ∀ i, ¬ Tree (ObjectRow R i) (d i+1) (fun _ => True)

variable [NeZero k] [Fintype I]

theorem mixed_rank (d : I → ℕ) (positive : ∀ i, 1 ≤ d i) (low : RanksBelow R d)
    (lp : 1 ≤ L) (big : 2*(L^2+L) < k) (room : ∀ i, 2^(d i+1)*L < k) (s : Finset I) :
    RanksBelow (MixedMatrix (ReducedMatrix R) k L s) (fun i => d i - if i ∈ s then 1 else 0) := by
  intro i t
  have a := reduced_promotion_bound R i (OtherPromotions s i) (nodup_toList _)
    (by simp [OtherPromotions]) (d i) k L lp big (room i) (low i)
  by_cases e : i ∈ s
  · simp only [ite_eq_left e,Nat.sub_add_cancel (positive i)] at t
    apply a.2
    refine push_decision_tree (ProfilePart e) (MixedTests i) ?_ t (fun _ _ => trivial)
    intro x y
    cases x with
    | original u _ => exact (u e).elim
    | profile _ w => exact promoted_entry big e y w
  simp only [ite_eq_right e,Nat.sub_zero] at t
  apply a.1
  refine push_decision_tree (OldPart e) (MixedTests i) ?_ t (fun _ _ => trivial)
  intro x y
  cases x with
  | original _ w => exact untouched_entry e y w
  | profile u _ => exact (e u).elim

omit [NeZero k] [DecidableEq I] in
theorem promotion_budget (d : I → ℕ) (L : ℕ) :
    ∃ k : ℕ, Odd k ∧ 2*(L^2+L) < k ∧ 4*L < k ∧ ∀ i, 2^(d i+1)*L < k := by
  let b := fun i => 2^(d i+1)*L
  let m := 2*(L^2+L) + 4*L + univ.sup b
  refine ⟨2*m+1,⟨m,rfl⟩,by unfold m; omega,by unfold m; omega,fun i => ?_⟩
  have g : b i ≤ univ.sup b := le_sup (mem_univ i)
  change b i < _
  unfold m
  omega

theorem recursive_promotions (d : I → ℕ) (positive : ∀ i, 1 ≤ d i) (low : RanksBelow R d)
    (lp : 1 ≤ L) (big : 2*(L^2+L) < k) (room : ∀ i, 2^(d i+1)*L < k)
    (s : Finset I) (active : s.Nonempty) :
    ∃ r : I → ℕ, (∑ i, r i) < ∑ i, d i ∧
      RanksBelow (MixedMatrix (ReducedMatrix R) k L s) r :=
  ⟨_,total_drop d positive s active,mixed_rank d positive low lp big room s⟩

end
end SparseFO
