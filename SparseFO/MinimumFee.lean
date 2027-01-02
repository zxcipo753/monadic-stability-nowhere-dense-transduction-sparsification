module
public import SparseFO.WeightedCuts

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X : Type} [Fintype X] {R : X → X → Prop} {w : X → ℕ}
  {U : Finset X} {k c m : ℕ}

def TraceSlope (R : X → X → Prop) (c : ℕ) :=
  ∀ A U : Finset X, (U.image (TraceAt R A)).card ≤ c*(A.card+1)

omit [Fintype X] in
theorem off_bound (U : Finset X) : U.offDiag.card ≤ U.card^2 := by
  rw [sq,← card_product]
  exact card_le_card fun e a => mem_product.mpr
    ⟨(mem_offDiag.mp a).1,(mem_offDiag.mp a).2.1⟩

theorem cheap_cut (trace : TraceSlope R c) (few : U.card^2 < 2^k)
    (pos : 0 < m) (large : c*(k*m+1) < U.card) (w : X → ℕ) :
    ∃ e ∈ U.offDiag, m * Fee R w e ≤ ∑ z, w z := by
  by_contra! high
  obtain ⟨A,size,h⟩ := small_sample pos high k
  have inj : Set.InjOn (TraceAt R A) U := by
    intro x a y b eq
    by_contra ne
    have t : (x,y) ∈ Remain R U.offDiag A := by
      refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨a,b,ne⟩,fun z hz d => d ?_⟩
      have e := congrArg (fun V : Finset X => z ∈ V) eq
      simpa [TraceAt,hz] using e
    have v := Nat.mul_le_mul_left (2^k) (card_pos.mpr ⟨_,t⟩)
    simp only [Nat.succ_eq_add_one,zero_add,mul_one] at v
    exact few.not_ge (v.trans (h.trans (off_bound _)))
  have r := trace A U
  rw [card_image_of_injOn inj] at r
  exact large.not_ge (r.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right size 1)))

def FeeFactor (c k : ℕ) := 2*(2*c*(k+1))

theorem cheap_minimum (trace : TraceSlope R c) (pc : 0 < c) (few : U.card^2 < 2^k)
    {e : X × X} (best : ∀ v ∈ U.offDiag, Fee R w e ≤ Fee R w v) :
    U.card * Fee R w e ≤ FeeFactor c k * ∑ z, w z := by
  let d := 2*c*(k+1)
  let m := U.card/d
  have pd : 0 < d := by unfold d; positivity
  have upper := Nat.div_add_mod U.card d
  have rem := Nat.mod_lt U.card pd
  have e1 : d*m ≤ U.card := Nat.mul_div_le _ _
  have e2 : U.card < d*m + d := by unfold m; omega
  change U.card * Fee R w e ≤ (2*d) * _
  by_cases pos : 0 < m
  · have large : c*(k*m+1) < U.card := by
      have t : 0 < c * ((k+1)*m) := by positivity
      have j := Nat.mul_le_mul_left c (show 1 ≤ m from pos)
      unfold d at e1
      nlinarith
    obtain ⟨v,h,q⟩ := cheap_cut trace few pos large w
    have z := (Nat.mul_le_mul_left m (best v h)).trans q
    have b : U.card ≤ (2*d)*m := by nlinarith
    exact (Nat.mul_le_mul_right _ b).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ z)
  have t : Fee R w e ≤ ∑ z, w z :=
    sum_le_sum fun z _ => by split <;> omega
  have u : m = 0 := Nat.eq_zero_of_not_pos pos
  rw [u,mul_zero] at e2
  exact Nat.mul_le_mul (by omega) t

end
end SparseFO
