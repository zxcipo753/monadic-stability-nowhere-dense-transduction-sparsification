module
public import SparseFO.FeeInvariant

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X : Type} [Fintype X] {h : ℕ} {U : Finset X} {l : List X}
    (P : X → X → Bool) (w : X → ℕ) {x : X} {t : FeeTree X h}

def FeesReady (U : Finset X) (l : List X) (x : X) (t : FeeTree X h) :=
  TracksFees U x l (fun y => Fee (BitRelation P) w (x,y)) t

theorem row_initialize (U : Finset X) (l : List X) (x : X) (h : ℕ) :
    FeesReady P w U l x (BallAdds P x w l univ.toList (BlankFees U x l h)).1 := by
  have a := tracks_update (tracks_blank (U := U) (x := x) (l := l) (h := h)) P w univ.toList
  simpa only [FeesReady,zero_add,initial_fee] using a

theorem row_transaction (v : FeesReady P w U l x t) (nl : l.Nodup) (e : X × X) (j : ℕ)
    (g : j < 2^h) (m : l[j]? = some e.1) :
    FeesReady P (DoubleWeight (BitRelation P) w e) (U.erase e.1) l x
      (Disable (BallAdds P x w l (SplitBalls P e).toList t).1 0 j) := by
  have a := tracks_retire (tracks_update v P w (SplitBalls P e).toList) nl j g m
  simpa only [FeesReady,fee_doubling] using a

def AccumulateFees (t : X → FeeTree X h) : List X → FeeKey (X × X)
  | [] => none
  | v::l => Cheaper ((RootFee (t v)).map (fun r => (r.1,v,r.2))) (AccumulateFees t l)

theorem best_in_rows (rows : X → FeeTree X h)
    (ready : ∀ x ∈ U, FeesReady P w U l x (rows x))
    (m : U ⊆ l.toFinset) (p : l.length ≤ 2^h) (large : 1 < U.card) :
    ∃ e ∈ U.offDiag, RootFee (rows e.1) = some (Fee (BitRelation P) w e,e.2) ∧
      ∀ a ∈ U.offDiag, Fee (BitRelation P) w e ≤ Fee (BitRelation P) w a := by
  obtain ⟨a,s,b,r,d⟩ := one_lt_card.mp large
  obtain ⟨e,ok,best⟩ := exists_min_image U.offDiag (Fee (BitRelation P) w)
    ⟨(a,b),mem_offDiag.mpr ⟨s,r,d⟩⟩
  obtain ⟨u,v,f⟩ := mem_offDiag.mp ok
  obtain ⟨j,t,k,q,z⟩ := tracks_min (ready _ u) m p v f
  exact ⟨(e.1,j),mem_offDiag.mpr ⟨u,t,k⟩,q,fun x g => z.trans (best x g)⟩

end
end SparseFO
