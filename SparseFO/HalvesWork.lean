module
public import SparseFO.MergeVisits

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {X : Type} [Fintype X] (P : X → X → Bool) (balls : List X)

def halvesWork : ℕ → List X → ℕ
  | 0,l => mergeWork P balls l
  | k+1,l =>
    if l.length ≤ 1 then 0 else
      let a := l.take (l.length/2)
      let b := l.drop (l.length/2)
      halvesWork k a + halvesWork k b +
        mergeWork P balls (SortHalves P balls k a ++ SortHalves P balls k b)

variable {balls} (f : balls.Nodup) (m : balls.toFinset = univ) {c : ℕ}
    (trace : TraceSlope (BitRelation P) c) (pc : 0 < c)
include f m trace pc

theorem halves_work (k : ℕ) (l : List X) (d : l.Nodup) (size : l.length ≤ 2^k) :
    let R := RunLimit c (BinaryLength (Fintype.card X))
    halvesWork P balls k l ≤ l.length * (Fintype.card X * (186*R^4)) * (k+1) := by
  intro R
  induction k generalizing l with
  | zero =>
    rw [halvesWork,zero_add,mul_one]
    have u := greedy_stop P (fun _ => 1) (show l.length ≤ 1 by simpa using size)
    have v := greedy_stop P (fun _ => 1) (show ([] : List X).length ≤ 1 by simp)
    simpa only [List.append_nil] using
      merge_size u v (by simpa only [List.append_nil] using d) f m trace pc
  | succ k ih =>
    rw [halvesWork]
    split
    · exact Nat.zero_le _
    let a := l.take (l.length/2)
    let b := l.drop (l.length/2)
    have left : a.Nodup := d.take
    have right : b.Nodup := d.drop
    rw [pow_succ] at size
    have len : a.length + b.length = l.length := by
      unfold a b; rw [← List.length_append,List.take_append_drop]
    have x := ih a left (by unfold a; rw [List.length_take]; omega)
    have y := ih b right (by unfold b; rw [List.length_drop]; omega)
    have u := halves_greedy P f m left k
    have v := halves_greedy P f m right k
    have q := (greedy_perm P left rfl u).append (greedy_perm P right rfl v)
    have join : a++b = l := List.take_append_drop _ _
    rw [join] at q
    have z := merge_size u v (q.nodup_iff.mpr d) f m trace pc
    rw [q.length_eq] at z
    apply (Nat.add_le_add (Nat.add_le_add x y) z).trans
    rw [← add_mul,← add_mul,len]
    exact le_of_eq (by ring)

theorem order_work (l : List X) (d : l.Nodup) :
    let R := RunLimit c (BinaryLength (Fintype.card X))
    halvesWork P balls (BinaryLength l.length) l ≤
      l.length * Fintype.card X * (186*R^5) := by
  intro R
  have size : l.length ≤ 2^BinaryLength l.length :=
    (Nat.le_succ _).trans (Nat.lt_pow_succ_log_self (by decide) _).le
  have b : BinaryLength l.length + 1 ≤ R := Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ
    (Nat.log_mono_right (Nat.succ_le_succ (List.Nodup.length_le_card d))))) (run_ge_log _ _)
  apply (halves_work P f m trace pc _ _ d size).trans
  apply (Nat.mul_le_mul_left _ b).trans
  exact le_of_eq (by unfold R; ring)

end
end SparseFO
