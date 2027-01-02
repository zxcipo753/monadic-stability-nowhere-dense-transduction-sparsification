module
public import SparseFO.TreeSteps

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X : Type} [Fintype X] {h : ℕ} (P : X → X → Bool)
    {balls l : List X} (a : balls.Nodup) (b : balls.toFinset = univ)
    (d : l.Nodup) (p : l.length ≤ 2^h)
include a b d p

theorem tree_search (n : ℕ) (s : List X) (w : X → ℕ) (t : X → FeeTree X h)
    (ns : s.Nodup) (sub : s.toFinset ⊆ l.toFinset) (en : s.length ≤ n)
    (ok : ∀ x ∈ s.toFinset, FeesReady P w s.toFinset l x (t x)) :
    GreedyList (BitRelation P) s.toFinset w (TreeSearch P balls l n s w t) := by
  induction n generalizing s w t with
  | zero => exact greedy_stop _ _ (by omega)
  | succ n ih =>
    rw [TreeSearch]
    split
    · exact greedy_stop _ _ (by assumption)
    have lg : 1 < s.toFinset.card := by rw [List.toFinset_card_of_nodup ns]; omega
    obtain ⟨⟨x,y⟩,u,e,g⟩ := greedy_scan t P w ok sub p lg s rfl
    have m : x ∈ s.toFinset := (mem_offDiag.mp u).1
    let v := s.filter (· != x)
    have q : v.toFinset = s.toFinset.erase x := by ext; simp [v,and_comm]
    have nv : v.Nodup := ns.filter _
    have le : v.length ≤ n := by
      have k := card_erase_add_one m
      rw [← q,List.toFinset_card_of_nodup ns,List.toFinset_card_of_nodup nv] at k
      omega
    have vv : v.toFinset ⊆ s.toFinset := q ▸ erase_subset _ _
    rw [e]
    dsimp only
    rw [put_next]
    apply GreedyList.next (x,y) u g
    rw [← inc_weights,← q]
    refine ih v _ _ nv (Subset.trans vv sub) le ?_
    intro z mem
    rw [q]
    exact step_ready P a b d p (List.mem_toFinset.mp (sub m)) (ok z (vv mem))

theorem compute_order (eq : DecidableEq X) :
    GreedyList (BitRelation P) l.toFinset (fun _ => 1) (@ComputeOrder X eq P balls l h) := by
  have same : eq = (fun x y : X => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  subst eq
  exact tree_search P a b d p _ _ _ _ d (Subset.refl _) le_rfl (fun x _ => seed_ready P a b x)

end
end SparseFO
