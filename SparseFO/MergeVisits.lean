module
public import SparseFO.MergeMeter

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {X : Type} [Fintype X] {P : X → X → Bool} {balls l r : List X} {c : ℕ}

theorem run_ge_log (m c : ℕ) : BinaryLength m + 1 ≤ RunLimit c (BinaryLength m) := by
  unfold RunLimit
  omega

theorem limit_merged {U V : Finset X} (a : GreedyList (BitRelation P) U (fun _ => 1) l)
    (b : GreedyList (BitRelation P) V (fun _ => 1) r) (d : (l++r).Nodup)
    (trace : TraceSlope (BitRelation P) c) (pc : 0 < c) :
    VisitLimit P (l++r) (BinaryLength (l++r).length)
      (updateWidth (RunLimit c (BinaryLength (Fintype.card X)))) := by
  have small := List.Nodup.length_le_card d
  have le : BinaryLength (l++r).length ≤ BinaryLength (Fintype.card X) :=
    Nat.succ_le_succ (Nat.log_mono_right (Nat.succ_le_succ small))
  have w := run_ge_log (Fintype.card X) c
  intro v f t zs
  rw [cached_adds]
  apply (ball_update_work trace pc a b v f zs t).trans
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  omega

theorem mass_bits {m R : ℕ} (a : m ≤ 2^R) : BinaryLength m ≤ R+2 := by
  have h : m+1 < 2^(R+2) := by
    rw [pow_add]
    have : 0 < 2^R := by positivity
    omega
  exact Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _) h

/-- An indexed update is charged in bits using the peak total weight
and the index lengths. The first term covers full scans of the balls
and active lists, initial row storage and root-to-leaf retirements. -/
def mergeWork (P : X → X → Bool) (balls l : List X) :=
  let t := BinaryLength (Fintype.card X)
  let read := BinaryLength (mergeMeter P balls l).peak + 2*t + 1
  (l.length * (Fintype.card X * (t+1)) + mergeVisits P balls l) * read

theorem merge_size {U V : Finset X} (a : GreedyList (BitRelation P) U (fun _ => 1) l)
    (b : GreedyList (BitRelation P) V (fun _ => 1) r) (d : (l++r).Nodup)
    (f : balls.Nodup) (m : balls.toFinset = univ)
    (trace : TraceSlope (BitRelation P) c) (pc : 0 < c) :
    let R := RunLimit c (BinaryLength (Fintype.card X))
    mergeWork P balls (l++r) ≤ (l++r).length * (Fintype.card X * (186*R^4)) := by
  intro R
  have t := run_ge_log (Fintype.card X) c
  have pos : 1 ≤ R := (Nat.le_add_left _ _).trans t
  obtain ⟨u,_,z⟩ := merge_bound P f m d trace pc (limit_merged a b d trace pc)
  have p : BinaryLength (mergeMeter P balls (l++r)).peak ≤ R+2 := mass_bits u
  have len : BinaryLength (mergeMeter P balls (l++r)).peak +
      2*BinaryLength (Fintype.card X)+1 ≤ 6*R := by
    change BinaryLength (Fintype.card X)+1 ≤ R at t
    omega
  have step : (R+1)*updateWidth R ≤ 30*R^3 := by
    apply le_trans (Nat.mul_le_mul (show R+1 ≤ 2*R by omega)
      (Nat.mul_le_mul (show 2*R+1 ≤ 3*R by omega) (show 1+4*R ≤ 5*R by omega)))
    exact le_of_eq (by ring)
  have y : BinaryLength (Fintype.card X)+1 ≤ R^3 :=
    t.trans (Nat.le_self_pow (by decide) _)
  unfold mergeWork
  apply le_trans (Nat.mul_le_mul (Nat.add_le_add (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ y)) (z.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ step)))) len)
  exact le_of_eq (by ring)

end
end SparseFO
