module
public import SparseFO.RackDecision

@[expose] public section
open Function Finset
namespace SparseFO

variable [PagePlan]

variable {L : ℕ → Type} [ShelfKeys L] {K : Structures L} {k m : ℕ}
    (a : Fits L (k+1)) {p : Bare L Empty} (d : Wiring p)

noncomputable def rackAnswer (r : RackOutput a m) := decideOnRack d (rackReader a r.1) r.2

def EvaluationRun (D : InputFamily L m) (x : Bool) (work : ℕ) :=
  ∃ r t, rackProgram k L a m D r t ∧ x = (rackAnswer a d r).1 ∧ work = t+(rackAnswer a d r).2

theorem evaluation_stops (D : InputFamily L m) :
    ∃ x t, EvaluationRun a d D x t ∧ ∀ y u, EvaluationRun a d D y u → x = y ∧ t = u := by
  obtain ⟨r,t,h,_⟩ := rack_halts a D
  refine ⟨_,_,⟨r,t,h,rfl,rfl⟩,?_⟩
  rintro y u ⟨s,l,g,rfl,rfl⟩
  obtain ⟨rfl,rfl⟩ := rack_unique k L a _ _ _ _ _ _ h g
  exact ⟨rfl,rfl⟩

theorem decision_time (q : StableInput K) {ε : ℝ} (pos : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ m (D : InputFamily L m), K _ (inputFamily D) →
      ∀ r, Represents a D r →
      DecisionTrace d (rackReader a r.1) r.2 ∧
      ((rackAnswer a d r).1 = true ↔ Interp (inputFamily D) p Empty.elim) ∧
      ((rackAnswer a d r).2:ℝ) ≤ A*((m:ℝ)+2)^(2+ε) := by
  obtain ⟨h,l⟩ := inner_slack (by norm_num : (1:ℝ) ≤ 2) pos
  obtain ⟨k₀,lim⟩ := rack_limit a q
  obtain ⟨M,c,sz⟩ := rack_growth a q h
  choose C nn read using fun j => rack_decision d (rackReader a j) (rack_sparse a q) h
  let B := ∑ j ∈ Icc 0 k₀, C j
  have b : 0 ≤ B := sum_nonneg fun j _ => nn j
  refine ⟨B*M^(2+innerSlack 2 ε),by positivity,?_⟩
  intro m D mem r st
  have le : C r.1 ≤ B := bounded_entry nn (lim m _ mem r.1 st.1)
  obtain ⟨g,s⟩ := rack_graph mem st
  obtain ⟨tr,ok,t⟩ := read r.1 m r.2 D (rack_read st) g s
  have v := (show (r.2.size:ℝ)+1 ≤ r.2.size+3 by linarith).trans (sz _ _ mem _ _ st)
  exact ⟨tr,ok,host_substitution c b h (by norm_num) (l 2 (by norm_num) le_rfl)
    (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity) v
    (t.trans (mul_le_mul_of_nonneg_right le (by positivity)))⟩

theorem evaluation_time (q : StableInput K) {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m (D : InputFamily L m), K _ (inputFamily D) →
      ∀ x t, EvaluationRun a d D x t →
        (x = true ↔ Interp (inputFamily D) p Empty.elim) ∧
        (t:ℝ) ≤ C*((m:ℝ)+2)^((k:ℝ)+3+ε) := by
  obtain ⟨A,u,answer⟩ := decision_time a d q pos
  obtain ⟨B,v,write⟩ := all_rack_times a q pos
  refine ⟨B+A,by positivity,?_⟩
  rintro m D mem x t ⟨r,l,h,rfl,rfl⟩
  obtain ⟨_,ok,price⟩ := answer _ D mem r (rack_sound a h)
  refine ⟨ok,?_⟩
  rw [Nat.cast_add,add_mul]
  exact add_le_add (write m D mem r l h) (price.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) m])
      (by linarith [Nat.cast_nonneg (α := ℝ) k])) u))

theorem evaluate_any (D : InputFamily L m) {x : Bool} {t : ℕ} (h : EvaluationRun a d D x t) :
    x = true ↔ Interp (inputFamily D) p Empty.elim := by
  obtain ⟨_,_,b⟩ := evaluation_time a d (bounded_input L m) one_pos
  exact (b m D ⟨inferInstance,le_of_eq (Nat.card_fin _)⟩ x t h).1

end SparseFO
