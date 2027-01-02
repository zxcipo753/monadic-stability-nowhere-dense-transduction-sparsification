module
public import SparseFO.ShelfExecution
public import SparseFO.ShelfScale

@[expose] public section
open Function Finset
namespace SparseFO


variable {L : ℕ → Type} [Fintype (SymbolSet L)]
    [Fintype (L 0)] [Encodable (L 0)] [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    (c : SymbolIndex L) {w s : ℕ} (a : Fits L w) (e : SymbolSet L ≃ Fin s)

/-- After receiving the two graphs, run the guarded search and the row
walk on the same numbered graph. Bounds include all failed tests. -/
theorem accelerated_rows {K : Structures L}
    (fin : ∀ X D, K X D → Finite X) (low : HalfStable K) :
    letI := canonicalIndex e
    letI := canonicalReader e
    let A := UniversalSchedule a
    ∃ (k : ℕ) (U : Type) (S : GraphReader (StepSymbol L (outputNames A k)) U)
      (b : ℕ) (f : U ⊕ Empty ≃ Fin b), ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m (D : InputFamily L (m+1)), PiecesOf K _ (inputFamily D) →
      let i := codeIndex c a 0 (sendInput D)
      let y := millSearch c a D
      i ≤ k ∧ FirstPass A (inputFamily D) i ∧ y.1 = i+1 ∧
      PortReport (A i) c 0 D i y.2.reverse ∧
      millTime c a D ≤ (onlinePlan c a (uniformMill c a).moves k).atSize (m+1) ∧
      ∃ t, ShelfExecution (SharedReader (WithEmpty A) (k+1)) S a f c
        (loadInput c 0 (sendInput D)) 0 i (finSuccEquiv m) t ∧
        (t:ℝ) ≤ C*((↑(m+1:ℕ):ℝ)+2)^(2+ε) := by
  let _ := canonicalIndex e
  let _ := canonicalReader e
  let _ : ∀ n, Finite (L n) := fun n => Finite.of_injective
    (fun u : L n => (⟨n,u⟩ : SymbolSet L)) (fun _ _ e => eq_of_heq (Sigma.mk.inj e).2)
  let A := UniversalSchedule a
  have ar : ∀ n, L n → n ≤ max 3 (w+1) := by
    rintro (_|n) r
    · exact Nat.zero_le _
    exact (Nat.succ_le_succ (a n r)).trans (le_max_right _ _)
  obtain ⟨g,sub⟩ := stable_envelope (pieces_stable fin (half_to_bounds fin low))
  obtain ⟨k,ok⟩ := scheduled_description a g
  obtain ⟨U,S,b,f,t⟩ := shelf_cascade a (le_max_left _ _) ar fin low ok (fun _ _ u v => sub _ _ v u)
  refine ⟨k,U,S,b,f,?_⟩
  intro ε pos
  have lo := pieces_stable fin (half_to_bounds fin low)
  obtain ⟨C,cc,count⟩ := interval_schedule c a (pieces_finite fin) (bounds_to_half lo) (half_pos pos)
  obtain ⟨M,B,r,z,t⟩ := t _ (half_pos pos)
  refine ⟨M+M+C*B,by positivity,?_⟩
  intro m D mem i y
  have j := code_index c a 0 D
  have ij := j.2 k (ok _ _ (sub _ _ ⟨0⟩ mem))
  obtain ⟨l,h,d⟩ := online_nonempty c a (uniformMill c a).moves D 0 rfl ij
  refine ⟨ij,j,?_,?_,?_,?_⟩
  · unfold y; rw [(mill_search c a D).1]; exact l
  · unfold y; rw [(mill_search c a D).1]; exact h
  · rw [(mill_search c a D).2]; exact d
  let s₀ := loadInput c 0 (sendInput D)
  have eq : tapeModel c s₀ 0 = inputFamily D := load_correct c 0 D
  have q := t _ _ c s₀ 0 (eq.symm ▸ mem) (finSuccEquiv m) i (eq.symm ▸ j)
  rw [Nat.card_fin] at q
  obtain ⟨v,trace,bd⟩ := shelf_execution _ _ _ _ _ _ _ _ _ q
  have price := shelf_scale r z (half_pos pos) (count _ 0 D mem) bd
  rw [add_halves] at price
  exact ⟨v,trace,price⟩

end SparseFO
