module
public import SparseFO.RackWindow

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} [ShelfKeys L]

/-- The same finite test depth and price suffice on all input sizes. -/
theorem finite_tests (b : ℕ → ℕ) (P : ℕ → Specimen L → Prop)
    (price : ∀ K : Structures L, StableInput K → ∃ C,
      ∀ D : Specimen L, K _ (inputFamily D.2) → P C D) :
    ∃ N, ∀ D : Specimen L, UnderReplies b N _ (inputFamily D.2) → P N D := by
  by_contra! no
  choose u ok bad using no
  obtain ⟨C,yes⟩ := price _ (sequence_bound b u ok)
  exact bad C (yes (u C) ⟨C,rfl⟩)

variable {k : ℕ} (a : Fits L (k+1)) {p : Bare L Empty} (d : Wiring p)

variable [PagePlan]

def RackPrices (ε : ℝ) (C : ℕ) (S : Specimen L) :=
  let m := S.1
  let D := S.2
  let v := (C:ℝ)*((m:ℝ)+2)^((k:ℝ)+3+ε)
  (∀ r t, rackProgram k L a m D r t →
    (t:ℝ) ≤ v ∧
    (r.2.size:ℝ) + EdgeNumber (r.2.graph.binary ()) univ ≤ C*((m:ℝ)+2)^(1+ε) ∧
    ∀ l : ℕ, m^(k+2) ≤ l → (t:ℝ) ≤ C*((l:ℝ)+2)^(1+1/((k:ℝ)+2)+ε)) ∧
  ∀ x t, EvaluationRun a d D x t → (t:ℝ) ≤ v

theorem larger_prices (ε : ℝ) {i j : ℕ} (le : i ≤ j) (D : Specimen L)
    (h : RackPrices a d ε i D) : RackPrices a d ε j D := by
  have u : (i:ℝ) ≤ j := by exact_mod_cast le
  constructor
  · intro r t run
    obtain ⟨b,c,f⟩ := h.1 r t run
    exact ⟨b.trans (mul_le_mul_of_nonneg_right u (by positivity)),
      c.trans (mul_le_mul_of_nonneg_right u (by positivity)),
      fun l lt => (f l lt).trans (mul_le_mul_of_nonneg_right u (by positivity))⟩
  intro x t run
  exact (h.2 x t run).trans (mul_le_mul_of_nonneg_right u (by positivity))

theorem priced_family {ε : ℝ} (pos : 0 < ε) (K : Structures L) (stable : StableInput K) :
    ∃ C, ∀ D : Specimen L, K _ (inputFamily D.2) → RackPrices a d ε C D := by
  obtain ⟨A,_,time⟩ := all_rack_times a stable pos
  obtain ⟨B,_,sz⟩ := rack_total a stable pos
  obtain ⟨E,_,ev⟩ := evaluation_time a d stable pos
  obtain ⟨F,_,dense⟩ := dense_rack_time a stable pos
  obtain ⟨C,h⟩ := exists_nat_gt (max (max A B) (max E F))
  obtain ⟨⟨u,v⟩,w,z⟩ := (show (A ≤ (C:ℝ) ∧ B ≤ C) ∧ E ≤ C ∧ F ≤ C by
    simpa only [max_le_iff] using h.le)
  refine ⟨C,?_⟩
  rintro ⟨m,D⟩ mem
  constructor
  · intro r t run
    exact ⟨(time m D mem r t run).trans (mul_le_mul_of_nonneg_right u (by positivity)),
      (sz m _ mem _ _ (rack_sound a run)).trans (mul_le_mul_of_nonneg_right v (by positivity)),
      fun l lt => (dense m D mem _ _ run l lt).trans
        (mul_le_mul_of_nonneg_right z (by positivity))⟩
  intro x t run
  exact (ev m D mem x t run).2.trans (mul_le_mul_of_nonneg_right w (by positivity))

theorem finite_prices (b : ℕ → ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∃ N, ∀ c : ℕ → ℕ, (∀ i < N, b i = c i) → ∀ m (D : InputFamily L m),
      UnderReplies c N _ (inputFamily D) → RackPrices a d ε N ⟨m,D⟩ := by
  obtain ⟨N,h⟩ := finite_tests b (RackPrices a d ε)
    (priced_family a d pos)
  exact ⟨N,fun _ e m D u => h ⟨m,D⟩ (earlier_replies (fun i lt => (e i lt).symm) le_rfl u)⟩

end SparseFO
