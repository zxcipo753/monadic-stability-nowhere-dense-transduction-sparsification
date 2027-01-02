module
public import SparseFO.RackProgram

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} [ShelfKeys L] {K : Structures L} {k w : ℕ}
    (a : Fits L (k+1))

def TimedRack (run : RackCode a) (K : Structures L) :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ m (D : InputFamily L m),
    PiecesOf K _ (inputFamily D) →
    ∃ r t, run m D r t ∧ Represents a D r ∧ (t:ℝ) ≤ C*((m:ℝ)+2)^((k:ℝ)+3+ε)

def TimedRound (step : RackRound a) (K : Structures L) (j : ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ m (D : InputFamily L (m+1)),
    PiecesOf K _ (inputFamily D) → ∀ H : RackFor (UniversalSchedule a) m j,
    Stamped (UniversalSchedule a) (prefixReduct (openNext D)) j H →
    ∃ r t, step m D ⟨j,H⟩ r t ∧ Represents a D r ∧
       (t:ℝ) ≤ C*((↑(m+1:ℕ):ℝ)+2)^((k:ℝ)+2+ε)

theorem series_sum {m t : ℕ} {C b : ℝ} (s : ℕ) (c : 0 ≤ C)
    (h : (t:ℝ) ≤ ((s:ℝ)+m*C)*((m:ℝ)+2)^b) :
    (t:ℝ) ≤ ((s:ℝ)+C)*((m:ℝ)+2)^(b+1) := by
  rw [Real.rpow_add_one (by positivity),← mul_assoc,mul_right_comm]
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) s)]

theorem series_increment {m t u : ℕ} {C b : ℝ} (s : ℕ) (c : 0 ≤ C) (bp : 0 ≤ b)
    (h : (t:ℝ) ≤ ((s:ℝ)+m*C)*((m:ℝ)+2)^b)
    (v : (u:ℝ) ≤ C*((↑(m+1:ℕ):ℝ)+2)^b) :
    (↑(t+u:ℕ):ℝ) ≤ ((s:ℝ)+↑(m+1:ℕ)*C)*((↑(m+1:ℕ):ℝ)+2)^b := by
  rw [Nat.cast_add,show (s:ℝ)+↑(m+1:ℕ)*C = s+m*C+C by push_cast; ring,add_mul]
  apply add_le_add _ v
  exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (by positivity) (by push_cast; linarith) bp) (by positivity))

theorem series_time (p : StableInput K) (step : RackRound a)
    (next : ∀ j, TimedRound a step K j) : TimedRack a (rackSeries a step) K := by
  intro ε pos
  choose C nn run using fun j => next j ε pos
  obtain ⟨cut,lim⟩ := rack_limit a p.pieces
  let M := ∑ j ∈ Icc 0 cut, C j
  have c : 0 ≤ M := sum_nonneg fun j _ => nn j
  let s := startVisits L
  let b := (k:ℝ)+2+ε
  have bp : 0 ≤ b := by unfold b; positivity
  refine ⟨(s:ℝ)+M,by positivity,?_⟩
  have runs (m : ℕ) (D : InputFamily L m) (mem : PiecesOf K _ (inputFamily D)) :
      ∃ r t, rackSeries a step m D r t ∧ Represents a D r ∧
        (t:ℝ) ≤ ((s:ℝ)+m*M)*((m:ℝ)+2)^b := by
    induction m with
    | zero =>
      refine ⟨rackStart a D,s,⟨rfl,rfl⟩,marker_stamp _ _ _ (fun _ => normalize_table _ _),?_⟩
      rw [Nat.cast_zero,zero_mul,add_zero]
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by norm_num) bp)
    | succ m ih =>
      obtain ⟨⟨j,H⟩,t,h,ok,bd⟩ := ih (dropFirst D) (drop_piece mem)
      have old : Stamped (UniversalSchedule a) (prefixReduct (openNext D)) j H := by
        rw [← drop_first]; exact ok
      have sub := smaller_piece (push_piece (finSuccEquiv m) _ mem)
      have le : C j ≤ M := bounded_entry nn (lim _ _ sub j old.1)
      obtain ⟨r,u,f,g,l⟩ := run j m D mem H old
      exact ⟨r,t+u,⟨⟨j,H⟩,t,u,h,f,rfl⟩,g,series_increment s c bp bd
        (l.trans (mul_le_mul_of_nonneg_right le (by positivity)))⟩
  intro m D mem
  obtain ⟨r,t,f,g,h⟩ := runs m D mem
  rw [show (k:ℝ)+3+ε = b+1 by unfold b; ring]
  exact ⟨r,t,f,g,series_sum s c h⟩

end SparseFO
