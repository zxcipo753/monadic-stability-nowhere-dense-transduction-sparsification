module
public import SparseFO.GreedyIntervals

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X : Type} [Fintype X] (P : X → X → Bool) (w : X → ℕ) (e : X × X) (x y : X)

omit [Fintype X] in
theorem sep_bit (z : X) : SepBit P x z y = true ↔ Disagrees (BitRelation P) (x,y) z := by
  cases a : P x z <;> cases b : P y z <;> simp [SepBit,Disagrees,BitRelation,a,b]

omit [Fintype X] in
theorem extra_sum (zs : List X) (n : zs.Nodup) :
    ExtraFee P x w zs y = ∑ z ∈ zs.toFinset, if Disagrees (BitRelation P) (x,y) z then w z else 0 := by
  induction zs with
  | nil => simp [ExtraFee]
  | cons z l ih =>
    obtain ⟨u,g⟩ := List.nodup_cons.mp n
    rw [List.toFinset_cons,sum_insert (by simpa using u),← ih g]
    simp only [ExtraFee,List.map_cons,List.sum_cons,sep_bit]

theorem initial_fee : ExtraFee P x w univ.toList y = Fee (BitRelation P) w (x,y) := by
  rw [extra_sum P w x y _ (nodup_toList _),toList_toFinset]
  rfl

def SplitBalls := univ.filter fun z => Disagrees (BitRelation P) e z

theorem fee_doubling :
    Fee (BitRelation P) w (x,y) + ExtraFee P x w (SplitBalls P e).toList y =
      Fee (BitRelation P) (DoubleWeight (BitRelation P) w e) (x,y) := by
  rw [extra_sum P w x y _ (nodup_toList _),toList_toFinset,SplitBalls,sum_filter,Fee,Fee,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  unfold DoubleWeight
  split_ifs <;> simp

omit [Fintype X] in
theorem blank_stays {h : ℕ} (l zs : List X) (t : FeeTree X h) (i : ℕ)
    (g : i < 2^h) (d : ReadFee t 0 i = none) :
    ReadFee (BallAdds P x w l zs t).1 0 i = none := by
  induction zs generalizing t with
  | nil => exact d
  | cons z zs ih =>
    rw [BallAdds]
    apply ih
    rw [read_runs _ _ _ g,d]
    split <;> rfl

end
end SparseFO
