module
public import SparseFO.FeeMeter

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {X : Type} [Fintype X] {h c k B : ℕ} (P : X → X → Bool) {balls l : List X}

def feeMass (U : Finset X) (w : X → ℕ) (c k : ℕ) :=
  (∑ z, w z)*(U.card+1)^FeeFactor c k

def meterBound (m : FeeMeter X) (U : Finset X) (w : X → ℕ) (c k N B : ℕ) :=
  m.visits ≤ N*((∑ z, m.changes z)*B) ∧
  m.peak ≤ feeMass U w c k ∧
  ∀ z, w z * 2^(m.changes z) ≤ feeMass U w c k

theorem sum_mass (U : Finset X) (w : X → ℕ) (c k : ℕ) : ∑ z, w z ≤ feeMass U w c k :=
  Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _)

theorem stopped_bound (s : List X) (w : X → ℕ) (c k N B : ℕ) :
    meterBound (stoppedMeter s w) s.toFinset w c k N B := by
  refine ⟨Nat.zero_le _,sum_mass _ _ _ _,fun z => ?_⟩
  simp only [stoppedMeter,pow_zero,mul_one]
  exact (single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ z)).trans (sum_mass _ _ _ _)

theorem meter_step (a : balls.Nodup) (b : balls.toFinset = univ)
    (U : Finset X) (w : X → ℕ) (x y : X) (N j : ℕ) (m : FeeMeter X)
    (writes : j ≤ N*((balls.filter fun z => SepBit P x z y).length*B))
    (drop : feeMass (U.erase x) (IncWeights P w x y) c k ≤ feeMass U w c k)
    (sub : meterBound m (U.erase x) (IncWeights P w x y) c k N B) :
    meterBound ⟨PutNext x y m.result,fun z => (if SepBit P x z y then 1 else 0) + m.changes z,
        j+m.visits,max (∑ z, w z) m.peak⟩ U w c k N B := by
  refine ⟨?_,max_le (sum_mass _ _ _ _) (sub.2.1.trans drop),?_⟩
  · dsimp only
    rw [sum_add_distrib,← separating_length P _ a b,add_mul,mul_add]
    exact Nat.add_le_add writes sub.1
  intro z
  apply le_trans _ ((sub.2.2 z).trans drop)
  simp only [IncWeights,pow_add]
  split <;> simp
  nlinarith

variable (a : balls.Nodup) (b : balls.toFinset = univ)
    (d : l.Nodup) (p : l.length ≤ 2^h) (lim : VisitLimit P l h B)
    (trace : TraceSlope (BitRelation P) c) (pc : 0 < c)
include a b d p lim trace pc

theorem measure_bound (n : ℕ) (s : List X) (w : X → ℕ) (t : X → FeeTree X h)
    (ns : s.Nodup) (sub : s.toFinset ⊆ l.toFinset) (en : s.length ≤ n)
    (ok : ∀ x ∈ s.toFinset, FeesReady P w s.toFinset l x (t x)) (few : s.toFinset.card^2 < 2^k) :
    meterBound (measureSearch P balls l n s w t) s.toFinset w c k l.length B := by
  induction n generalizing s w t with
  | zero => rw [measureSearch]; exact stopped_bound _ _ _ _ _ _
  | succ n ih =>
    rw [measureSearch]
    split
    · exact stopped_bound _ _ _ _ _ _
    have lg : 1 < s.toFinset.card := by rw [List.toFinset_card_of_nodup ns]; omega
    obtain ⟨⟨x,y⟩,u,e,g⟩ := greedy_scan t P w ok sub p lg s rfl
    have m : x ∈ s.toFinset := (mem_offDiag.mp u).1
    let v := s.filter (· != x)
    have q : v.toFinset = s.toFinset.erase x := by ext; simp [v,and_comm]
    have nv : v.Nodup := ns.filter _
    have le : v.length ≤ n := by
      have r := card_erase_add_one m
      rw [← q,List.toFinset_card_of_nodup ns,List.toFinset_card_of_nodup nv] at r
      omega
    have vv : v.toFinset ⊆ s.toFinset := q ▸ erase_subset _ _
    rw [e]
    dsimp only
    apply meter_step P a b _ _ x y _ _ _ (fee_writes P l lim d w t _)
    · rw [inc_weights]
      exact potential_drop trace pc few u g
    rw [← q]
    refine ih v _ _ nv (vv.trans sub) le ?_
      (lt_of_le_of_lt (Nat.pow_le_pow_left (card_le_card vv) _) few)
    intro z mem
    rw [q,cached_adds]
    exact step_ready P a b d p (List.mem_toFinset.mp (sub m)) (ok z (vv mem))

end
end SparseFO
