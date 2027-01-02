module
public import SparseFO.RackSeries

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} [ShelfKeys L] {K : Structures L} {m k : ℕ}

theorem old_size (a : Fits L (k+1)) (p : StableInput K) {δ : ℝ} (pos : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m (D : InputFamily L (m+1)),
      PiecesOf K _ (inputFamily D) → ∀ j (H : RackFor (UniversalSchedule a) m j),
      Stamped (UniversalSchedule a) (prefixReduct (openNext D)) j H →
      (H.size:ℝ)+3 ≤ C*((↑(m+1:ℕ):ℝ)+2)^(1+δ) := by
  obtain ⟨C,c,t⟩ := rack_growth a p.pieces pos
  refine ⟨C,c,?_⟩
  intro m D mem j H st
  have h := smaller_piece (push_piece (finSuccEquiv m) _ mem)
  exact (t _ _ h j H st).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by push_cast; linarith) (by positivity)) c)

theorem nat_power_allow {x : ℝ} (one : 1 ≤ x) (r : ℕ) {δ : ℝ} (p : 0 < δ) :
    x^(r+2) ≤ (1:ℝ)*x^((r:ℝ)+2+δ) := by
  rw [one_mul,← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le one (by push_cast; linarith)

theorem table_power {m n f : ℕ} {C ε : ℝ} (c : 0 ≤ C) (p : 0 < ε)
    (h : (n:ℝ)+3 ≤ C*((m:ℝ)+2)^(1+innerSlack (k+2) ε)) :
    (↑(f*((m+2)^(k+2)+(n+3)^(k+2)):ℕ):ℝ) ≤
      f*(1+1*C^((k:ℝ)+2+innerSlack (k+2) ε))*((m:ℝ)+2)^((k:ℝ)+2+ε) := by
  have b : (1:ℝ) ≤ k+2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have one : (1:ℝ) ≤ m+2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨d,z⟩ := inner_slack b p
  have l := host_substitution c (show (0:ℝ) ≤ 1 by norm_num) d b (z _ b le_rfl)
    one (by positivity) h (nat_power_allow
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) k d)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_pow,Nat.cast_add,Nat.cast_add,
    Nat.cast_ofNat,Nat.cast_ofNat,mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (nat_power_allow one k p) l) (by positivity)

theorem rack_table_bound (a : Fits L (k+1)) (p : StableInput K) (j : ℕ)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m (D : InputFamily L (m+1)),
      PiecesOf K _ (inputFamily D) → ∀ H : RackFor (UniversalSchedule a) m j,
      Stamped (UniversalSchedule a) (prefixReduct (openNext D)) j H →
      (tablePass a ⟨j,H⟩:ℝ) ≤ B*((↑(m+1:ℕ):ℝ)+2)^((k:ℝ)+2+ε) := by
  have b : (1:ℝ) ≤ k+2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨C,c,t⟩ := old_size a p (inner_slack b pos).1
  refine ⟨tableFactor a j*(1+1*C^((k:ℝ)+2+innerSlack (k+2) ε)),by positivity,?_⟩
  intro m D mem H st
  exact table_power c pos (t m D mem j H st)

variable [PagePlan]

theorem bottom_time (a : Fits L 1) (p : StableInput K) (j : ℕ) :
    TimedRound (k := 0) a (bottomRound a) K j := by
  intro ε pos
  let T := rackTags a j
  let _ := baseInk L T
  let _ := baseLabels L T
  have d : 0 < issueSlack ε := (inner_slack (by norm_num : (1:ℝ) ≤ 2) (half_pos pos)).1
  obtain ⟨A,ap,cost⟩ := rack_table_bound (k := 0) a p j pos
  obtain ⟨M,b,h⟩ := old_size (k := 0) a p d
  have nd := isolate_sparse (rack_sparse a p.pieces)
  obtain ⟨C,c,t⟩ := issue_estimate a (rackReader a j) (smallReader L T)
    p.pieces.fin p.pieces.low nd pos b
  refine ⟨A+C,by positivity,?_⟩
  intro m D mem H st
  have old := rack_read st
  obtain ⟨g,s⟩ := rack_graph (smaller_piece (push_piece (finSuccEquiv m) _ mem)) st
  let E := addIsolate (H.graph.binary ())
  have sub : SubgraphFamily (IsolateFamily (RackFamily a (PiecesOf K))) _ E :=
    ⟨_,E,Function.Embedding.refl _,⟨_,_,g,rfl⟩,fun _ _ e => e⟩
  have sz : (↑(H.size+1:ℕ):ℝ)+1 ≤ M*((↑(m+1:ℕ):ℝ)+2)^(1+issueSlack ε) := by
    apply le_trans _ (h m D mem j H st)
    push_cast; linarith
  obtain ⟨r,u,e,l⟩ := t _ _ _ _ (finSuccEquiv H.size) D H.graph H.point _ _ mem old
    (numeric_binary a (openNext D) H.graph H.point) sub (isolate_simple s) sz
  obtain ⟨run,ok⟩ := issue_sound _ _ _ e
  refine ⟨r,tablePass (k := 0) a ⟨j,H⟩+u,⟨u,?_,rfl⟩,ok,?_⟩
  · rw [base_panel _ _ old.1]
    exact run
  rw [Nat.cast_add,add_mul]
  exact add_le_add (cost _ _ mem H st) (by simpa only [Nat.cast_zero,zero_add] using l)

end SparseFO
