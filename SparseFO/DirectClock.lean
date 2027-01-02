module
public import SparseFO.DirectTrace

@[expose] public section
open Function Finset
namespace SparseFO


variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    [Fintype (L 0)] [Encodable (L 0)] [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    (c : SymbolIndex L) {w m : ℕ} (a : Fits L w) [ReadableKey (Σ n, L n)]

variable (e : EnumPlan) (d : BitFiles)

theorem direct_clock {i n y} (u : ReachesOutput (nextTrial c a m d) i n y)
    (h : StopsAt (nextTrial c a m d) i) :
    DirectTrace c a e m d i (executionWork (nextTrial c a m d) (costedTrial c a m d) i h) y := by
  induction u with
  | last g =>
    rw [executionWork]
    split
    · rw [Nat.add_zero]
      exact .accept ((dispatch_trial c a e _ _ _ _ _).mpr ⟨g.symm,rfl⟩)
    next l => simp [g] at l
  | @next i j n y g t ih =>
    rw [executionWork]
    split
    next l => simp [g] at l
    next l =>
      obtain rfl := Sum.inr.inj (g.symm.trans l)
      exact .reject ((dispatch_trial c a e _ _ _ _ _).mpr ⟨g.symm,rfl⟩) (ih _)

theorem direct_clock_unique {i t y} (u : DirectTrace c a e m d i t y)
    (h : StopsAt (nextTrial c a m d) i) :
    t = executionWork (nextTrial c a m d) (costedTrial c a m d) i h ∧
    y = runUntil (nextTrial c a m d) i h := by
  induction u with
  | accept r =>
    obtain ⟨g,rfl⟩ := (dispatch_trial c a e _ _ _ _ _).mp r
    rw [executionWork,runUntil]
    constructor
    · split
      · exact (Nat.add_zero _).symm
      next f => simp [← g] at f
    split
    next f => exact Sum.inl.inj (g.trans f)
    next f => simp [← g] at f
  | reject r _ ih =>
    obtain ⟨g,rfl⟩ := (dispatch_trial c a e _ _ _ _ _).mp r
    obtain ⟨t,v⟩ := ih (stop_next h g.symm)
    rw [executionWork,runUntil]
    constructor
    · split
      next f => simp [← g] at f
      next f =>
        obtain rfl := Sum.inr.inj (g.trans f)
        exact congrArg (_+·) t
    split
    next f => simp [← g] at f
    next f =>
      obtain rfl := Sum.inr.inj (g.trans f)
      exact v

theorem direct_run (D : InputFamily L m) (t : ℕ) (y : AnswerFile) :
    DirectTrace c a e m (dataFiles D) 0 t y ↔ t = millTime c a D ∧ y = millSearch c a D := by
  have h : StopsAt (nextTrial c a m (dataFiles D)) 0 := mill_stops c a D
  constructor
  · intro r; exact direct_clock_unique c a e _ r h
  rintro ⟨rfl,rfl⟩
  obtain ⟨n,z,u⟩ := (show StopsAt (nextTrial c a m (dataFiles D)) 0 from mill_stops c a D)
  have p : millSearch c a D = z := run_until h u
  rw [p]
  exact direct_clock c a e _ u h

end SparseFO
