module
public import SparseFO.RackIssueRate

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} [ShelfKeys L] {K : Structures L} {k m j : ℕ} (a : Fits L (k+1)) (h : WiredBounds L) (d : ℕ)

theorem stamp_rate {D : StructureOn L (Fin m)} {H : RackFor (UniversalSchedule a) m j}
    (mem : Nonempty (Fin m) → NumericalTheory h _ D) (st : Stamped (UniversalSchedule a) D j H) :
    (H.size:ℝ)+3 ≤ vertexRate a h d*((m:ℝ)+2)^(1+tolerance d) := by
  have y := vertex_rate a h d mem st.1
  rwa [← rack_size st,Nat.card_fin] at y

theorem old_rate (b : Controls (PiecesOf K) h) {D : InputFamily L (m+1)}
    (mem : PiecesOf K _ (inputFamily D)) {H : RackFor (UniversalSchedule a) m j}
    (st : Stamped (UniversalSchedule a) (prefixReduct (openNext D)) j H) :
    (H.size:ℝ)+3 ≤ vertexRate a h d*((↑(m+1:ℕ):ℝ)+2)^(1+tolerance d) := by
  have l := smaller_piece (push_piece (finSuccEquiv m) _ mem)
  exact (stamp_rate a h d (numerical_memory h b l) st).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by push_cast; linarith)
      (by have := (tolerance_range d).1; positivity)) (by positivity))

def tableRate (j : ℕ) :=
  tableFactor a j * (1+(vertexRate a h (nextPrecision (k+2) d)+1)^(k+2+1))

theorem table_rate (b : Controls (PiecesOf K) h) {D : InputFamily L (m+1)}
    (mem : PiecesOf K _ (inputFamily D)) {H : RackFor (UniversalSchedule a) m j}
    (st : Stamped (UniversalSchedule a) (prefixReduct (openNext D)) j H) :
    (tablePass a ⟨j,H⟩:ℝ) ≤ tableRate a h d j*((↑(m+1:ℕ):ℝ)+2)^((k:ℝ)+2+tolerance d) := by
  let l := nextPrecision (k+2) d
  let C := vertexRate a h l
  have eq : tolerance l = innerSlack (k+2) (tolerance d) := by
    rw [rate_step,Nat.cast_add,Nat.cast_ofNat]
  have u := old_rate a h l b mem st
  rw [eq] at u
  have t := table_power (k := k) (f := tableFactor a j) (Nat.cast_nonneg C) (tolerance_range d).1 u
  have v := rate_power C (k+2) l
  rw [Nat.cast_add,Nat.cast_ofNat,eq] at v
  apply t.trans
  conv => rhs; rw [tableRate,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right v 1)
    (by positivity)) (by positivity)

def PricedRack (run : RackCode a) (K : Structures L) (d C : ℕ) :=
  ∀ m (D : InputFamily L m), PiecesOf K _ (inputFamily D) →
    ∃ r t, run m D r t ∧ Represents a D r ∧ (t:ℝ) ≤ C*((m:ℝ)+2)^((k:ℝ)+3+tolerance d)

def PricedStep (step : RackRound a) (K : Structures L) (j d C : ℕ) :=
  ∀ m (D : InputFamily L (m+1)), PiecesOf K _ (inputFamily D) →
    ∀ H : RackFor (UniversalSchedule a) m j,
      Stamped (UniversalSchedule a) (prefixReduct (openNext D)) j H →
    ∃ r t, step m D ⟨j,H⟩ r t ∧ Represents a D r ∧
      (t:ℝ) ≤ C*((↑(m+1:ℕ):ℝ)+2)^((k:ℝ)+2+tolerance d)

end SparseFO
