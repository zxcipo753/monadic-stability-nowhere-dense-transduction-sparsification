module
public import SparseFO.BalancedOrder

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X : Type} [Fintype X] (P : X → X → Bool)
    {balls l : List X} (a : balls.Nodup) (b : balls.toFinset = univ)

theorem greedy_perm {U : Finset X} {v : List X} (d : l.Nodup) (e : U = l.toFinset)
    (g : GreedyList (BitRelation P) U (fun _ => 1) v) : v.Perm l := by
  obtain ⟨nd,s⟩ := greedy_list g
  apply (List.perm_ext_iff_of_nodup nd d).mpr
  intro x
  rw [← List.mem_toFinset,← List.mem_toFinset (l := l),s,e]

include a b

theorem fresh_greedy (d : l.Nodup) :
    GreedyList (BitRelation P) l.toFinset (fun _ => 1) (SortFresh P balls l) := by
  rw [fresh_order]
  exact compute_order P a b d
    (le_trans (Nat.le_succ _) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le) _

theorem halves_greedy (d : l.Nodup) (n : ℕ) :
    GreedyList (BitRelation P) l.toFinset (fun _ => 1) (SortHalves P balls n l) := by
  induction n generalizing l with
  | zero => exact fresh_greedy P a b d
  | succ n ih =>
    rw [SortHalves]
    split
    · exact greedy_stop _ _ (by assumption)
    let m := l.length/2
    have u := greedy_perm P (show (l.take m).Nodup from d.take) rfl (ih (show (l.take m).Nodup from d.take))
    have v := greedy_perm P (show (l.drop m).Nodup from d.drop) rfl (ih (show (l.drop m).Nodup from d.drop))
    have q := u.append v
    rw [List.take_append_drop] at q
    have k := fresh_greedy P a b (q.nodup_iff.mpr d)
    have eq : (SortHalves P balls n (l.take m) ++ SortHalves P balls n (l.drop m)).toFinset =
        l.toFinset := by ext; simp only [List.mem_toFinset,q.mem_iff]
    rw [eq] at k
    exact k

theorem computed_runs (eq : DecidableEq X) (d : l.Nodup) {c : ℕ}
    (trace : TraceSlope (BitRelation P) c) (pc : 0 < c) (z : X) :
    let v := @BallOrder X eq P balls l
    v.Perm l ∧ Starts (fun x => P x z) False v ≤ RunLimit c (BinaryLength (Fintype.card X)) := by
  have same : eq = (fun x y : X => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  subst eq
  have g := halves_greedy P a b d (BinaryLength l.length)
  exact ⟨greedy_perm P d rfl g,greedy_runs trace pc g z⟩

end
end SparseFO
