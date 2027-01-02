module
public import SparseFO.TreeSearch

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X : Type} [Fintype X] {h : ℕ} (P : X → X → Bool)
    {balls l s : List X} (a : balls.Nodup) (b : balls.toFinset = univ)

theorem greedy_stop (w : X → ℕ) (m : s.length ≤ 1) :
    GreedyList (BitRelation P) s.toFinset w s := by
  cases s with
  | nil =>
    simpa using GreedyList.stop (R := BitRelation P) ∅ w (by simp)
  | cons x s =>
    have e : s = [] := by simpa using m
    subst s
    simpa using GreedyList.stop (R := BitRelation P) {x} w (by simp)

include a b in
theorem seed_ready (x : X) : FeesReady P (fun _ => 1) l.toFinset l x
    (BallAdds P x (fun _ => 1) l balls (SeedRow l h x)).1 := by
  rw [seed_row]
  have e (y : X) : ExtraFee P x (fun _ => 1) balls y =
      Fee (BitRelation P) (fun _ => 1) (x,y) := by
    rw [extra_sum _ _ _ _ _ a,b]; rfl
  simpa only [FeesReady,zero_add,e] using tracks_update
    (tracks_blank (U := l.toFinset) (x := x) (l := l) (h := h)) P (fun _ => 1) balls

include a b in
theorem step_ready {x y v : X} {t : FeeTree X h} {w : X → ℕ} (d : l.Nodup)
    (p : l.length ≤ 2^h) (u : x ∈ l) (z : FeesReady P w s.toFinset l v t) :
    FeesReady P (IncWeights P w x y) (s.toFinset.erase x) l v
      (Disable (BallAdds P v w l (balls.filter (fun k => SepBit P x k y)) t).1 0 (l.idxOf x)) := by
  let zs := balls.filter fun k => SepBit P x k y
  have eq : zs.toFinset = SplitBalls P (x,y) := by
    ext k
    have mem : k ∈ balls := List.mem_toFinset.mp (by rw [b]; exact mem_univ k)
    simp [zs,SplitBalls,mem,sep_bit]
  have same (j : X) : ExtraFee P v w zs j = ExtraFee P v w (SplitBalls P (x,y)).toList j := by
    rw [extra_sum _ _ _ _ _ (a.filter _),eq,extra_sum _ _ _ _ _ (nodup_toList _),toList_toFinset]
  have g := lt_of_lt_of_le (List.idxOf_lt_length_of_mem u) p
  have k : l[l.idxOf x]? = some x := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem u),List.getElem_idxOf]
  have f := tracks_retire (tracks_update z P w zs) d _ g k
  rw [inc_weights]
  simpa only [FeesReady,same,fee_doubling] using f

end
end SparseFO
