module
public import SparseFO.SitePrices

@[expose] public section
open Function Finset
namespace SparseFO
open scoped Classical
noncomputable section
variable {n l Q : ℕ} {S : Finset (Fin n)} {E : Fin n → Fin n → Prop}

def visitMasks (s : Simple E) (Q : ℕ) :
    ℕ → {l : ℕ} → {S : Finset (Fin n)} → PrefixRun E (3*Radius Q) l S → List (Finset (Fin n))
  | 0,_,_,_ => []
  | k+1,_,S,H =>
    if S.Nonempty then
      let A := rankLayout E S (Radius Q)
      S :: (List.finRange A.blocks.length).flatMap fun i => ClusterPiece A i ::
        visitMasks s Q k (AdvanceHistory s (rankPaths H A i) (piece_sub A i))
    else []

theorem flat_site_steps (g : BitStore) (p : SiteOp) {m : ℕ} (w : Fin m → List (Finset (Fin n))) :
    siteSteps n g p (((List.finRange m).flatMap w).map maskWord) =
      ∑ i, siteSteps n g p ((w i).map maskWord) := by
  have h (l : List (Fin m)) :
      siteSteps n g p ((l.flatMap w).map maskWord) =
        (l.map fun i => siteSteps n g p ((w i).map maskWord)).sum := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons,List.map_append,List.map_cons,List.sum_cons,← ih]
      simp only [siteSteps,List.map_append,List.sum_append]
  have e : (List.finRange m).toFinset = univ := by ext; simp
  rw [h,← List.sum_toFinset _ (List.nodup_finRange m),e]

theorem cons_site (g : BitStore) (p : SiteOp) (S : Finset (Fin n)) (l : List (Finset (Fin n))) :
    siteSteps n g p ((S::l).map maskWord) =
      p.steps n g (maskWord S) + 1 + siteSteps n g p (l.map maskWord) := by
  simp only [siteSteps,List.map_cons,List.sum_cons]

theorem visited_sites {g : BitStore} (e : ShowsGraph g E) (s : Simple E)
    (b k : ℕ) (H : PrefixRun E (3*Radius Q) l S) :
    siteSteps n g (siteCode b) ((visitMasks s Q k H).map maskWord) ≤ 16*graphPass s Q b H := by
  induction k generalizing S l with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [visitMasks,graphPass]
    split
    next a =>
      dsimp only
      rw [cons_site,flat_site_steps,mul_add,mul_sum]
      refine Nat.add_le_add (site_price e a Q b) (sum_le_sum ?_)
      intro i _
      rw [cons_site,mul_add]
      obtain ⟨x,t,_⟩ := piece_center (rankLayout E S (Radius Q)) i
      exact Nat.add_le_add (site_price e ⟨x,t⟩ Q b) (ih _)
    exact Nat.zero_le _

end
end SparseFO
