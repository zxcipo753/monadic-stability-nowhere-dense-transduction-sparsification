module
public import SparseFO.PoolStages

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J : Type} {n m : ℕ}
    {D : PoolData L X}

variable [∀ k, Countable (L k)] [∀ o, Nonempty (X o)] (A : ∀ o, StructureOn L (X o))
  (j : ℕ → PoolJob)

def RealPull (A : ∀ o, StructureOn L (X o)) (D : PoolData L X) :=
  ∀ {I : Type} (p : Bare (PoolLang L) I), FamilyTest A (fun o v => Interp (D o) p (Sum.inl ∘ v))

theorem pool_invariant (low : SingletonBounds (RealFamily A)) (n : ℕ) :
    SingletonBounds (RealFamily (HistoryAt A j n)) ∧ RealPull A (HistoryAt A j n) := by
  induction n with
  | zero =>
    constructor
    · intro P _ p
      obtain ⟨m,h⟩ := pool_stability low p
      refine ⟨m,?_⟩
      rintro _ _ ⟨o,e⟩
      cases e
      exact h _ _ (A o) (PoolOrigin _) (family_mem A o)
    intro I p
    obtain ⟨q,e⟩ := pool_uniform p
    exact ⟨q,fun o v => (e _ _ (A o) (PoolOrigin _) v).symm⟩
  | succ n ih =>
    have d := history_ready A j n
    rw [HistoryAt]
    rcases step_cases (j n) d with e|⟨B,h,G,e,u⟩ <;> rw [e]
    · exact ih
    have a := pool_language G d
    constructor
    · apply layer_stability _ a (fun _ => .inr (PoolOrigin _)) _ u ih.1
      refine ⟨.atom (k := 1) (.inr (.inl (true,0))) (fun _ => ()),fun o v => ?_⟩
      dsimp only
      rw [pool_inc G o (show LevelAt (.inr (PoolOrigin (X o))) ≤ n from Nat.zero_le _)]
      exact (pool_ready G d).anchor o (v ())
    intro I p
    obtain ⟨b,t⟩ := layer_preimage _ a p
    apply ft_congr (ih.2 b)
    intro o v
    exact t o (Sum.inl ∘ v)

theorem whole_stable (low : SingletonBounds (RealFamily A)) :
    SingletonBounds (RealFamily (WholePool A j)) := by
  intro P _ p
  obtain ⟨n,h⟩ := (pool_agree A j p).exists
  obtain ⟨l,t⟩ := (pool_invariant A j low n).1 P p
  refine ⟨l,?_⟩
  rintro _ _ ⟨o,e⟩ M ⟨a,b,g⟩
  cases e
  apply t _ _ (family_mem _ o) M
  exact ⟨a,b,fun i k => by unfold Evaluate at *; rw [← h o]; exact g i k⟩

theorem whole_pull (low : SingletonBounds (RealFamily A)) : RealPull A (WholePool A j) := by
  intro I p
  obtain ⟨n,h⟩ := (pool_agree A j p).exists
  apply ft_congr ((pool_invariant A j low n).2 p)
  intro o v
  unfold Interp
  rw [h o]

def FairPool (j : ℕ → PoolJob) := ∀ a m, ∃ n ≥ m, j n = a

omit [∀ o, Nonempty (X o)] in
theorem pool_menu (I : Type) [Fintype I] (p : Bare (PoolLang L) I) :
    ∃ i, ∀ᶠ n in atTop, ∀ o,
      Interp (HistoryAt A j n o) (MenuAt _ I i) = Interp (WholePool A j o) p := by
  obtain ⟨i,t⟩ := (formula_menu (PoolLang L) I).choose_spec p
  refine ⟨i,?_⟩
  filter_upwards [pool_agree A j p] with n h
  intro o
  exact (t _ _).symm.trans (congrFun (h o).symm Empty.elim)

omit [∀ o, Nonempty (X o)] in
theorem whole_list (start : ℕ) (fair : FairPool j) {k t : ℕ} (p : Bare (PoolLang L) (Fin k))
    (r : Bare (PoolLang L) (Fin k ⊕ Fin k))
    (ok : ∀ᶠ n in atTop, ListReady (WholePool A j) n t p r) :
    ∃ n ≥ start, ListRealized (WholePool A j) n p r (PoolGraph L n (Fin k)) ∧
      ListReady (WholePool A j) n t p r := by
  obtain ⟨i,hi⟩ := pool_menu A j _ p
  obtain ⟨l,hl⟩ := pool_menu A j _ r
  obtain ⟨m,h⟩ := eventually_atTop.1 ((hi.and hl).and (ok.and (eventually_ge_atTop start)))
  obtain ⟨n,le,e⟩ := fair (.inl (k,t,i,l)) m
  obtain ⟨⟨u,v⟩,a,later⟩ := h n le
  have b : ListReady (HistoryAt A j n) n t (MenuAt _ (Fin k) i) (MenuAt _ _ l) := by
    simpa only [ListReady,u,v] using a
  refine ⟨n,later,fun o => ?_,a⟩
  have g (z x) : RuleGraph (WholePool A j o) (PoolGraph L n (Fin k)) z x ↔
      Interp (WholePool A j o) p z ∧
        FreshSlot n ((ListLayer b).slot o z) = x := by
    unfold RuleGraph
    rw [whole_graph,HistoryAt,e,PoolStep,dite_eq_left b,pool_graph]
    exact and_congr (iff_of_eq (congrFun (u o) _)) Iff.rfl
  refine ⟨fun z x t => ⟨((g _ _).mp t).1,?_⟩,fun z d => ⟨_,(g _ _).mpr ⟨d,rfl⟩⟩,?_⟩
  · rw [← ((g _ _).mp t).2]; rfl
  intro x y z w hz hw
  rw [← ((g _ _).mp hz).2,← ((g _ _).mp hw).2,← v o]
  have t := row_slot _ _ o (b.2.2.2.1 o) x y
  simpa [ListLayer,FreshSlot] using t

omit [∀ o, Nonempty (X o)] in
theorem whole_pair (fair : FairPool j) {s : ℕ} (p : Bare (PoolLang L) TwoRoles)
    (ok : ∀ᶠ n in atTop, PairReady (WholePool A j) n s p) :
    ∃ n, PairRealized (WholePool A j) n p (PoolGraph L n TwoRoles) := by
  obtain ⟨i,hi⟩ := pool_menu A j _ p
  obtain ⟨m,h⟩ := eventually_atTop.1 (hi.and ok)
  obtain ⟨n,le,e⟩ := fair (.inr (s,i)) m
  obtain ⟨u,a⟩ := h n le
  have b : PairReady (HistoryAt A j n) n s (MenuAt _ _ i) := by simpa only [PairReady,u] using a
  refine ⟨n,fun o => ?_⟩
  have g (z x) : RuleGraph (WholePool A j o) (PoolGraph L n TwoRoles) z x ↔
      Interp (WholePool A j o) p z ∧ FreshSlot n (Packed z) = x := by
    unfold RuleGraph
    rw [whole_graph,HistoryAt,e,PoolStep,dite_eq_left b,pool_graph]
    exact and_congr (iff_of_eq (congrFun (u o) _)) Iff.rfl
  refine ⟨fun z x t => ⟨((g _ _).mp t).1,?_⟩,fun z d => ⟨_,(g _ _).mpr ⟨d,rfl⟩⟩,?_⟩
  · rw [← ((g _ _).mp t).2]; rfl
  intro x y z w hz hw
  rw [← ((g _ _).mp hz).2,← ((g _ _).mp hw).2]
  simp [FreshSlot,packed_inj.eq_iff]

end
end SparseFO
