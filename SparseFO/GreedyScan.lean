module
public import SparseFO.FeeTransaction

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X : Type} {h : ℕ} (rows : X → FeeTree X h)

abbrev PairOffer (x : X) : FeeKey (X × X) :=
  (RootFee (rows x)).map fun r => (r.1,x,r.2)

theorem offers_minimal (s : List X) (x : X) (a : x ∈ s) :
    Beats (AccumulateFees rows s) (PairOffer rows x) := by
  induction s with
  | nil => contradiction
  | cons u s ih =>
    obtain ⟨_,l,r⟩ := cheaper_spec (PairOffer rows u) (AccumulateFees rows s)
    rcases List.mem_cons.mp a with rfl|v
    · exact l
    exact beats_trans r (ih v)

theorem offers_origin (s : List X) (w : ℕ) (a b : X)
    (m : AccumulateFees rows s = some (w,a,b)) :
    a ∈ s ∧ RootFee (rows a) = some (w,b) := by
  induction s with
  | nil => contradiction
  | cons u s ih =>
    have z := (cheaper_spec (PairOffer rows u) (AccumulateFees rows s)).1
    rcases z with g|g
    · have t : PairOffer rows u = some (w,a,b) := g.symm.trans m
      obtain ⟨⟨k,j⟩,e,v⟩ := Option.map_eq_some_iff.mp t
      cases v
      exact ⟨List.mem_cons_self,e⟩
    obtain ⟨v,e⟩ := ih (g.symm.trans m)
    exact ⟨List.mem_cons_of_mem _ v,e⟩

variable [Fintype X] {U : Finset X} {l : List X} (P : X → X → Bool) (w : X → ℕ)

theorem row_attained {x y : X} {t : FeeTree X h} {n : ℕ}
    (r : FeesReady P w U l x t) (v : RootFee t = some (n,y)) :
    y ∈ U ∧ x ≠ y ∧ n = Fee (BitRelation P) w (x,y) := by
  obtain ⟨i,_,s,e⟩ := (min_fee r.1 0).1
  rw [zero_add] at s
  rw [v,r.2 i s] at e
  cases c : l[i]? with
  | none => rw [c,FeeSlot] at e; contradiction
  | some b =>
    rw [c,FeeSlot] at e
    split at e
    · rename_i g
      cases e
      exact ⟨g.1,g.2,rfl⟩
    contradiction

theorem greedy_scan (ready : ∀ x ∈ U, FeesReady P w U l x (rows x))
    (m : U ⊆ l.toFinset) (p : l.length ≤ 2^h) (large : 1 < U.card) (s : List X)
    (active : s.toFinset = U) :
    ∃ e ∈ U.offDiag, AccumulateFees rows s = some (Fee (BitRelation P) w e,e) ∧
      ∀ a ∈ U.offDiag, Fee (BitRelation P) w e ≤ Fee (BitRelation P) w a := by
  obtain ⟨e,k,v,best⟩ := best_in_rows P w rows ready m p large
  have g : e.1 ∈ s := List.mem_toFinset.mp (by rw [active]; exact (mem_offDiag.mp k).1)
  have f : PairOffer rows e.1 = some (Fee (BitRelation P) w e,e) := by rw [PairOffer,v]; rfl
  obtain ⟨n,⟨x,y⟩,a,z⟩ := offers_minimal rows s _ g _ _ f
  obtain ⟨u,b⟩ := offers_origin rows s n x y a
  have t : x ∈ U := active ▸ List.mem_toFinset.mpr u
  obtain ⟨r,d,rfl⟩ := row_attained P w (ready x t) b
  exact ⟨(x,y),mem_offDiag.mpr ⟨t,r,d⟩,a,fun j o => z.trans (best j o)⟩

end
end SparseFO
