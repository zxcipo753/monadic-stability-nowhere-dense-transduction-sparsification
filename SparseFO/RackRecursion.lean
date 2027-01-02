module
public import SparseFO.RackPreparation

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} [ShelfKeys L] {K : Structures L} {k w : ℕ}

theorem lower_slots (a : Fits L (k+2)) (p : StableInput K) (j : ℕ) {ε : ℝ} (pos : 0 < ε) :
    let T := rackTags a j
    letI := extensionKeys L T
    let b := lower_fits (T := T) a
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m (D : InputFamily L (m+1)),
      PiecesOf K _ (inputFamily D) → ∀ H : RackFor (UniversalSchedule a) m j,
      Stamped (UniversalSchedule a) (prefixReduct (openNext D)) j H →
      ∀ u : RackOutput b (H.size+1), Represents b (rackChild D H) u →
      (u.2.size:ℝ)+1 ≤ M*((↑(m+1:ℕ):ℝ)+2)^(1+ε) := by
  intro T b
  let _ := extensionKeys L T
  let J := afterTag (UniversalSchedule a) K j
  have q : StableInput J := ⟨after_finite,bounds_to_half (after_stable p.fin p.low)⟩
  obtain ⟨d,e⟩ := inner_slack (le_refl (1:ℝ)) pos
  obtain ⟨C,c,size⟩ := old_size a p d
  obtain ⟨B,h,child⟩ := rack_growth b q.pieces d
  refine ⟨B*C^(1+innerSlack 1 ε),by positivity,?_⟩
  intro m D mem H st u r
  have v := child _ _ (after_member mem st) _ _ r
  rw [Nat.cast_add_one,show (H.size:ℝ)+1+2 = H.size+3 by ring] at v
  exact (show (u.2.size:ℝ)+1 ≤ u.2.size+3 by linarith).trans (host_substitution c h d le_rfl
    (e _ le_rfl le_rfl) (by linarith [Nat.cast_nonneg (α := ℝ) (m+1)]) (by positivity)
      (size _ D mem j H st) v)

theorem lower_run (a : Fits L (k+2)) (p : StableInput K) (j : ℕ) (run : RackLevel k)
    (ih : ∀ (L : ℕ → Type) [ShelfKeys L] (b : Fits L (k+1)) (J : Structures L),
      StableInput J → TimedRack b (run L b) J)
    {ε : ℝ} (pos : 0 < ε) :
    let T := rackTags a j
    letI := extensionKeys L T
    let b := lower_fits (T := T) a
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m (D : InputFamily L (m+1)),
      PiecesOf K _ (inputFamily D) → ∀ H : RackFor (UniversalSchedule a) m j,
      Stamped (UniversalSchedule a) (prefixReduct (openNext D)) j H →
      ∃ u t, run _ b _ (rackChild D H) u t ∧ Represents b (rackChild D H) u ∧
        (t:ℝ) ≤ B*((↑(m+1:ℕ):ℝ)+2)^((k:ℝ)+3+ε) := by
  intro T b
  let _ := extensionKeys L T
  let J := afterTag (UniversalSchedule a) K j
  have q : StableInput J := ⟨after_finite,bounds_to_half (after_stable p.fin p.low)⟩
  have bp : 1 ≤ (k:ℝ)+3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨d,e⟩ := inner_slack bp pos
  obtain ⟨C,c,size⟩ := old_size a p d
  obtain ⟨B,h,child⟩ := ih _ b J q _ d
  refine ⟨B*C^((k:ℝ)+3+innerSlack (k+3) ε),by positivity,?_⟩
  intro m D mem H st
  obtain ⟨u,t,r,l,v⟩ := child _ (rackChild D H) (after_member mem st)
  rw [Nat.cast_add_one,show (H.size:ℝ)+1+2 = H.size+3 by ring] at v
  exact ⟨u,t,r,l,host_substitution c h d bp (e _ bp le_rfl)
    (by linarith [Nat.cast_nonneg (α := ℝ) (m+1)]) (by positivity)
    (size _ D mem j H st) v⟩

variable [PagePlan]

theorem lower_time (a : Fits L (k+2)) (p : StableInput K) (j : ℕ) (run : RackLevel k)
    (ih : ∀ (L : ℕ → Type) [ShelfKeys L] (b : Fits L (k+1)) (J : Structures L),
      StableInput J → TimedRack b (run L b) J) :
    TimedRound a (childRound a run) K j := by
  intro ε pos
  let T := rackTags a j
  let _ := extensionKeys L T
  let b := lower_fits (T := T) a
  let J := afterTag (UniversalSchedule a) K j
  have q : StableInput J := ⟨after_finite,bounds_to_half (after_stable p.fin p.low)⟩
  have sp : 0 < issueSlack ε := (inner_slack (by norm_num : (1:ℝ) ≤ 2) (half_pos pos)).1
  obtain ⟨A,ap,cost⟩ := rack_table_bound a p j pos
  obtain ⟨B,bp,call⟩ := lower_run a p j run ih pos
  obtain ⟨M,mp,sz⟩ := lower_slots a p j sp
  obtain ⟨limit,lim⟩ := rack_limit b q.pieces
  choose C nn get using fun i => issue_estimate a (rackReader a j) (rackReader b i)
    p.pieces.fin p.pieces.low (rack_sparse b q.pieces) pos mp
  let V := ∑ i ∈ Icc 0 limit, C i
  have vp : 0 ≤ V := sum_nonneg fun i _ => nn i
  refine ⟨A+(B+V),by positivity,?_⟩
  intro m D mem H st
  obtain ⟨u,l,child,ok,ct⟩ := call m D mem H st
  have mid := after_member mem st
  have old := rack_read st
  have new := child_read old.1 (rack_read ok)
  obtain ⟨edge,s⟩ := rack_graph mid ok
  have le : C u.1 ≤ V := bounded_entry nn (lim _ _ mid _ ok.1)
  obtain ⟨r,d,h,t⟩ := get u.1 _ _ _ _ (Equiv.refl _) D H.graph H.point
    u.2.graph _ mem old new edge s (sz m D mem H st u ok)
  obtain ⟨fire,sound⟩ := issue_sound _ _ _ h
  refine ⟨r,tablePass a ⟨j,H⟩+(l+d),⟨u,l,d,child,fire,rfl⟩,sound,?_⟩
  rw [Nat.cast_add,Nat.cast_add,add_mul,add_mul]
  apply add_le_add (cost _ D mem H st)
  rw [show (↑(k+1:ℕ):ℝ)+2+ε = k+3+ε by push_cast; ring]
  refine add_le_add ct (t.trans ?_)
  exact mul_le_mul le (Real.rpow_le_rpow_of_exponent_le
    (by linarith [Nat.cast_nonneg (α := ℝ) (m+1)]) (by linarith [Nat.cast_nonneg (α := ℝ) k]))
      (by positivity) vp

theorem recursive_racks (a : Fits L (k+1)) (p : StableInput K) :
    TimedRack a (rackProgram k L a) K := by
  induction k generalizing L K with
  | zero =>
    rw [rackProgram]
    exact series_time a p _ (bottom_time a p)
  | succ k ih =>
    rw [rackProgram]
    exact series_time a p _ (fun j => lower_time a p j _ (fun _ _ b _ q => ih b q))

end SparseFO
