module
public import SparseFO.FeeTotals

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {X : Type} [Fintype X] (P : X → X → Bool) (balls l : List X)

def seeded (x : X) :=
  (CachedAdds P (MakeIndex P l) x (fun _ => 1) balls (SeedRow l (BinaryLength l.length) x)).1

def mergeMeter := measureSearch P balls l l.length l (fun _ => 1) (seeded P balls l)

def mergeVisits := feeWrites P l (fun _ => 1) (SeedRow l (BinaryLength l.length)) balls +
    (mergeMeter P balls l).visits

theorem merge_meter : (mergeMeter P balls l).result = SortFresh P balls l := by
  rw [mergeMeter,measure_search]; rfl

def updateWidth (R : ℕ) := (2*R+1)*(1+4*R)

variable {balls l} {c : ℕ}

theorem fresh_mass (U : Finset X) (c : ℕ) :
    let t := BinaryLength (Fintype.card X)
    U.card^2 < 2^(2*t) ∧ feeMass U (fun _ => 1) c (2*t) ≤ 2^(RunLimit c t) := by
  intro t
  have p : Fintype.card X+1 < 2^t := Nat.lt_pow_succ_log_self (by decide) _
  have b : U.card+1 ≤ 2^t := (Nat.add_le_add_right (card_le_univ _) 1).trans p.le
  constructor
  · rw [Nat.mul_comm 2 t,pow_mul]
    exact Nat.pow_lt_pow_left (by omega) (by decide)
  rw [feeMass,sum_const,smul_eq_mul,mul_one,card_univ,RunLimit,pow_add,pow_add,pow_one,pow_mul]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left b _)

theorem merge_bound (a : balls.Nodup) (b : balls.toFinset = univ)
    (d : l.Nodup) (trace : TraceSlope (BitRelation P) c) (pc : 0 < c)
    {B : ℕ} (lim : VisitLimit P l (BinaryLength l.length) B) :
    let R := RunLimit c (BinaryLength (Fintype.card X))
    (mergeMeter P balls l).peak ≤ 2^R ∧
    (∀ z, (mergeMeter P balls l).changes z ≤ R) ∧
    mergeVisits P balls l ≤ l.length * (Fintype.card X*((R+1)*B)) := by
  intro R
  obtain ⟨few,mass⟩ := fresh_mass l.toFinset c
  have p : l.length ≤ 2^BinaryLength l.length :=
    (Nat.le_succ _).trans (Nat.lt_pow_succ_log_self (by decide) _).le
  have ready (x) (_ : x ∈ l.toFinset) :
      FeesReady P (fun _ => 1) l.toFinset l x (seeded P balls l x) := by
    rw [seeded,cached_adds]
    exact seed_ready P a b x
  have bound := measure_bound P a b d p lim trace pc _ _ _ _ d (Subset.refl _) le_rfl ready few
  have g (z) : (mergeMeter P balls l).changes z ≤ R := by
    have v := (bound.2.2 z).trans mass
    rw [one_mul] at v
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp v
  refine ⟨bound.2.1.trans mass,g,?_⟩
  have sum := sum_le_sum (s := univ) (fun z _ => g z)
  rw [sum_const,card_univ,smul_eq_mul] at sum
  apply (Nat.add_le_add (fee_writes P l lim d _ _ balls) bound.1).trans
  have eq : balls.length = Fintype.card X := by
    rw [← List.toFinset_card_of_nodup a,b,card_univ]
  rw [eq]
  apply le_trans (Nat.add_le_add le_rfl
    (Nat.mul_le_mul_left l.length (Nat.mul_le_mul_right B sum)))
  exact le_of_eq (by ring)

end
end SparseFO
