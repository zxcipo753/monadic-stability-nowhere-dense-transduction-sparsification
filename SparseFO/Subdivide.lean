module
public import SparseFO.RichPairs
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
namespace SparseFO

variable {X : Type} {E : X → X → Prop} {s v : Finset X} {p a c t h : ℕ}

theorem routes_mono (R : Routes E v t h) (sub : v ⊆ s) : Nonempty (Routes E s t h) :=
  ⟨{ R with mem := fun i => sub (R.mem i),
            inside := fun i j ij k kh => sub (R.inside i j ij k kh) }⟩

def ReductionFactor (t c : ℕ) := 2*(t*t)*c + 4

def DensityCost (t : ℕ) : ℕ → ℕ
  | 0 => 1
  | p+1 => 10*(t * ReductionFactor t (DensityCost t p))

theorem shrink_numbers {n m w e : ℕ} (ha : 0 < a) (ht : 0 < t) (hn : 0 < n)
    (small : (t * ReductionFactor t c * a)*m ≤ n*t)
    (many : n ≤ 2*w) (cover : w ≤ e * (t*t)) :
    m*a ≤ n ∧ c*a*m < e := by
  have bound : ReductionFactor t c * a * m ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ ht
    rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm t n]
    exact small
  unfold ReductionFactor at bound
  constructor
  · calc
      m*a = 1*a*m := by ring
      _ ≤ _ := le_trans (Nat.mul_le_mul_right m
        (Nat.mul_le_mul_right a (by omega : 1 ≤ 2*(t*t)*c+4))) bound
  by_contra! bad
  have loop : n ≤ 2*(t*t)*c*a*m := calc
    n ≤ 2*(c*a*m*(t*t)) := many.trans
      (Nat.mul_le_mul_left _ (cover.trans (Nat.mul_le_mul_right _ bad)))
    _ = _ := by ring
  have pos : 0 < m := by
    by_contra! zero
    simp [Nat.eq_zero_of_le_zero zero] at loop
    omega
  have lt : 2*(t*t)*c*a*m < (2*(t*t)*c+4)*a*m :=
    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by omega) ha) pos
  exact (lt_irrefl n) (lt_of_le_of_lt loop (lt_of_lt_of_le lt bound))

theorem dense_reduction (simple : Simple E) (ha : 0 < a) (ht : 0 < t)
    (big : 10*(t * ReductionFactor t c * a)*s.card < IncCount E s s) :
    Nonempty (Routes E s t 2) ∨
      ∃ u J, Simple J ∧ Nonempty (Bisection E J s u) ∧ u.card*a ≤ s.card ∧
        c*a*u.card < IncCount J u u := by
  let d := t * ReductionFactor t c * a
  have ht4 : 4*t ≤ d := by
    calc
      4*t = t*4*1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by unfold ReductionFactor; omega)) ha
  obtain ⟨v,sub,non,deg⟩ := high_core simple big
  obtain ⟨u,uv,b,bv,dis,sm,many,all⟩ :=
    many_witnesses simple (by omega : 0 < d) ht4 deg
  by_cases rich : Nonempty (Routes E s t 2)
  · exact Or.inl rich
  obtain ⟨J,hJ,B,cover⟩ := poor_graph simple (uv.trans sub) (bv.trans sub) dis rich all
  obtain ⟨shrink,high⟩ := shrink_numbers ha ht (card_pos.mpr non) sm many cover
  exact Or.inr ⟨u,J,hJ,B,shrink.trans (card_le_card sub),high⟩

/-- After p reductions, the order would be strictly smaller than one. -/
theorem dyadic_subdivision (ht : 0 < t) (ha : 0 < a) (simple : Simple E)
    (size : s.card < a^p) (dense : DensityCost t p*a*s.card < IncCount E s s) :
    ∃ h, 1 ≤ h ∧ h ≤ 2^p ∧ Nonempty (Routes E s t h) := by
  induction p generalizing s E with
  | zero =>
    rw [pow_zero] at size
    have : s = ∅ := card_eq_zero.mp (by omega)
    simp [this,IncCount] at dense
  | succ p ih =>
    rw [DensityCost,Nat.mul_assoc 10 _ a] at dense
    rw [pow_succ] at size ⊢
    rcases dense_reduction simple ha ht dense with ok|⟨u,J,hJ,⟨B⟩,shrink,high⟩
    · have : 0 < 2^p := Nat.pow_pos (by decide)
      exact ⟨2,by decide,by omega,ok⟩
    obtain ⟨l,hl,le,⟨R⟩⟩ := ih hJ (Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt shrink size)) high
    exact ⟨2*l,by omega,by omega,lift_routes R B⟩

end SparseFO
