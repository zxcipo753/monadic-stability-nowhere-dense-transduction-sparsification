module
public import SparseFO.RackTablePrice

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} [ShelfKeys L] {K : Structures L} {k m j : ℕ} (a : Fits L (k+1)) (h : WiredBounds L) (d : ℕ)

def seriesRate (h : WiredBounds L) (C : ℕ → ℕ) :=
  startVisits L + ∑ j ∈ Icc 0 (cutNumber a h+1), C j

theorem series_rate (z : Controls (PiecesOf K) h) (step : RackRound a) (C : ℕ → ℕ)
    (run : ∀ j, PricedStep a step K j d (C j)) :
    PricedRack a (rackSeries a step) K d (seriesRate a h C) := by
  let M : ℝ := ↑(∑ j ∈ Icc 0 (cutNumber a h+1), C j)
  have c : 0 ≤ M := Nat.cast_nonneg _
  have pos := (tolerance_range d).1
  let s := startVisits L
  let b := (k:ℝ)+2+tolerance d
  have bp : 0 ≤ b := by unfold b; positivity
  have runs (m : ℕ) (D : InputFamily L m) (mem : PiecesOf K _ (inputFamily D)) :
      ∃ r t, rackSeries a step m D r t ∧ Represents a D r ∧
        (t:ℝ) ≤ ((s:ℝ)+m*M)*((m:ℝ)+2)^b := by
    induction m with
    | zero =>
      refine ⟨rackStart a D,s,⟨rfl,rfl⟩,marker_stamp _ _ _ (fun _ => normalize_table _ _),?_⟩
      rw [Nat.cast_zero,zero_mul,add_zero]
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by norm_num) bp)
    | succ m ih =>
      obtain ⟨⟨j,H⟩,t,recRun,ok,bd⟩ := ih (dropFirst D) (drop_piece mem)
      have old : Stamped (UniversalSchedule a) (prefixReduct (openNext D)) j H := by
        rw [← drop_first]; exact ok
      have sub := smaller_piece (push_piece (finSuccEquiv m) _ mem)
      have le : (C j:ℝ) ≤ M := Nat.cast_le.mpr
        (single_le_sum (f := C) (fun _ _ => Nat.zero_le _) (mem_Icc.mpr
          ⟨Nat.zero_le _,selected_number a h (numerical_memory h z sub) old.1⟩))
      obtain ⟨r,u,f,g,l⟩ := run j m D mem H old
      exact ⟨r,t+u,⟨⟨j,H⟩,t,u,recRun,f,rfl⟩,g,series_increment s c bp bd
        (l.trans (mul_le_mul_of_nonneg_right le (by positivity)))⟩
  intro m D mem
  obtain ⟨r,t,f,g,h⟩ := runs m D mem
  rw [show (k:ℝ)+3+tolerance d = b+1 by unfold b; ring]
  rw [seriesRate,Nat.cast_add]
  exact ⟨r,t,f,g,series_sum s c h⟩



def bottomRate (a : Fits L 1) (h : WiredBounds L) (d j : ℕ) :=
  let T := rackTags a j
  letI := baseInk L T
  letI := baseLabels L T
  tableRate (k := 0) a h d j +
    issueRate a (rackReader a j) (smallReader L T) (banNumber a h) d h (vertexRate a h (issueIndex d))

variable [PagePlan]

theorem bottom_rate (a : Fits L 1) (z : Controls (PiecesOf K) h) (j : ℕ) :
    PricedStep (k := 0) a (bottomRound a) K j d (bottomRate a h d j) := by
  let T := rackTags a j
  let _ := baseInk L T
  let _ := baseLabels L T
  intro m D mem H st
  have sub := smaller_piece (push_piece (finSuccEquiv m) _ mem)
  have old := rack_read st
  have s := (rack_graph sub st).2
  have edge : BudgetGraph (banNumber a h) (addIsolate (H.graph.binary ())) :=
    fun r bad => ban_number a h r (numerical_memory _ z sub) st
      (isolate_minor (by unfold banNumber; omega) bad)
  have sz : (↑(H.size+1:ℕ):ℝ)+1 ≤ vertexRate a h (issueIndex d)*
      ((↑(m+1:ℕ):ℝ)+2)^(1+tolerance (issueIndex d)) := by
    apply le_trans _ (old_rate (k := 0) a h (issueIndex d) z mem st)
    push_cast; linarith
  obtain ⟨r,u,e,l⟩ := issue_rate a (rackReader a j) (smallReader L T) (banNumber a h) d h _
    _ _ _ _ (finSuccEquiv H.size) D H.graph H.point _ _
    (numerical_memory _ z mem ⟨0⟩) old (numeric_binary a (openNext D) H.graph H.point)
    edge (isolate_simple s) sz
  obtain ⟨run,ok⟩ := issue_sound _ _ _ e
  refine ⟨r,tablePass (k := 0) a ⟨j,H⟩+u,⟨u,?_,rfl⟩,ok,?_⟩
  · rw [base_panel _ _ old.1]
    exact run
  rw [Nat.cast_add,bottomRate,Nat.cast_add,add_mul]
  apply add_le_add (table_rate (k := 0) a h d z mem st)
  rw [Nat.cast_zero,zero_add]
  exact l

end SparseFO
