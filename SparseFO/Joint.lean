module
public import SparseFO.BranchLimits

@[expose] public section
open Filter Finset
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {I A B : Type} {F : GraphCode L I A} {W : TrialStage → Type}
  {U : Ultrafilter TrialPlace} {H : ∀ s, StructureOn L (W s)}
  {G : ∀ s, Display F B (H s)} {Z : Display F B (HistoryModel H U)}
  {C : Atlas (HistoryModel H U) (Past W U) Z.sort}
  {h : LadderBook L} {r : ℕ}

/-- A branch in a projected graph may share vertices with others, but
at a shared vertex the attending branches have distinct labels.
An edge contracted by the projection counts as contact as well. -/
def ProjectedMinor {X : Type} (E : X → X → Prop) (P : Type) (r n : ℕ) :=
  ∃ (S : Fin n → X → Prop) (c : Fin n → X) (l : ∀ i x, S i x → P),
    (∀ i, S i (c i)) ∧
    (∀ i j x (a : S i x) (b : S j x), l i x a = l j x b → i = j) ∧
    (∀ i x, S i x → Within E (S i) (c i) r x) ∧
    ∀ i j, i ≠ j → ∃ x y, S i x ∧ S j y ∧ (x = y ∨ E x y)

theorem ordinary_projection {X : Type} {E : X → X → Prop} {n : ℕ}
    (h : CliqueMinor E r n) : ProjectedMinor E Unit r n := by
  obtain ⟨S,c,cen,dis,walk,contact⟩ := h
  refine ⟨S,c,fun _ _ _ => (),cen,fun i j x a b _ => dis i j x a b,walk,fun i j ne => ?_⟩
  obtain ⟨x,y,a,b,e⟩ := contact i j ne
  exact ⟨x,y,a,b,Or.inr e⟩

theorem no_branch_family {P : Type} [Finite P] [Finite I] [Finite A] (law : IndexLaw U)
    (mem : ∀ s, Gamma h _ (H s)) (sparse : SparseDisplay Z)
    (minor : ∀ s : TrialStage, ProjectedMinor (VisibleEdge (G s).graph) P r s.2) : False := by
  let _ : ∀ s, Nonempty (W s) := fun s => (mem s).1
  have lim : Gamma h _ (HistoryModel H U) :=
    gamma_limit (W := FamilyAt W) (D := fun w => H w.stage) U (fun _ => mem _)
  let _ := lim.1
  have el := past_elementary H U
  obtain ⟨small,all⟩ := sparse
  obtain ⟨C,hc,allowed,fo⟩ := all _ el
  unfold ProjectedMinor at minor
  choose S c label cen dis walk contact using minor
  obtain ⟨z,t,hz,ht,ind⟩ := center_pair law hc c
  have ex (w : TrialPlace) : ∃ x y, LateIndex w false ≠ LateIndex w true →
      InPart S false w x ∧ InPart S true w y ∧ (x = y ∨ VisibleEdge (G w.stage).graph x y) := by
    by_cases ne : LateIndex w false ≠ LateIndex w true
    · obtain ⟨x,y,p⟩ := contact w.stage _ _ ne
      exact ⟨x,y,fun _ => p⟩
    exact ⟨AtCenter c false w,AtCenter c true w,fun bad => (ne bad).elim⟩
  choose x y e using ex
  have ne : Mean U (fun w => LateIndex w false ≠ LateIndex w true) :=
    Eventually.mono (ordered_indices law
      (show Late 0 < Late 1 from Sum.Lex.inr_lt_inr_iff.mpr (Nat.zero_lt_succ 0)))
        fun _ lt => lt.ne
  have yes := Eventually.mono ne e
  obtain ⟨u,hu⟩ := limit_exists G Z x
  obtain ⟨v,hv⟩ := limit_exists G Z y
  have l := branch_walk law hc S label dis hz hu false
    (Eventually.mono yes fun _ g => walk _ _ _ g.1)
  have m := branch_walk law hc S label dis ht hv true
    (Eventually.mono yes fun _ g => walk _ _ _ g.2.1)
  have between : Within (VisibleEdge Z.graph) (OffModel C) u 1 v := by
    by_cases eq : Mean U (fun w => x w = y w)
    · exact Or.inl ⟨within_end l,limit_equal hu hv eq⟩
    have edge := limit_edge hu hv (Eventually.mono (Eventually.and yes ((mean_neg U _).mpr eq))
      fun _ g => g.1.2.2.resolve_left g.2)
    exact Or.inr ⟨within_end m,u,⟨within_end l,rfl⟩,edge⟩
  have off (d) : OffModel C d → d.2 ∉ Resident (C d) := fun a => a
  have nz := branch_outside law hc S label dis hz false (Eventually.of_forall fun _ => cen _ _)
  have nt := branch_outside law hc S label dis ht true (Eventually.of_forall fun _ => cen _ _)
  have follow := fun {a b n} (w : Within (VisibleEdge Z.graph) (OffModel C) a n b) =>
    (paths_off_model (gamma_bounds h) lim el allowed small fo w).2.1
  obtain ⟨a,sa⟩ := allowed_covered (gamma_bounds h) lim el (allowed z) nz
  have sb := (follow m a).mpr ((follow between a).mp ((follow l a).mp sa))
  exact (independent_different (gamma_bounds h) lim el sa sb (off z nz) (off t nt) ind)
    ((dependence_equivalence (gamma_bounds h) lim el).refl _)

/-- Uniform over all nonempty models of the chosen scheme of singleton
exclusions. The number of predicates and their rectangle bounds need
not be uniform in this stronger formulation, provided the graph has
the same fixed interpretation and each display satisfies the rules. -/
theorem projected_sparsity (P : Type) [Finite P] [Finite I] [Finite A] (h : LadderBook L) (F : GraphCode L I A)
    (V : ∀ (X : Type) (D : StructureOn L X), Gamma h X D → Display F B D)
    (sparse : ∀ X D d, SparseDisplay (V X D d)) (r : ℕ) :
    ∃ b, ∀ X D d, ¬ ProjectedMinor (VisibleEdge (V X D d).graph) P r b := by
  by_contra! bad
  choose X D d m using bad
  let W := fun s : TrialStage => X s.2
  let H : ∀ s, StructureOn L (W s) := fun s => D s.2
  let G : ∀ s, Display F B (H s) := fun s => V _ _ (d s.2)
  obtain ⟨U,law⟩ := index_limit Unit Blocks
  have lim : Gamma h _ (HistoryModel H U) :=
    gamma_limit (W := FamilyAt W) (D := fun w => H w.stage) U (fun w => d w.stage.2)
  exact no_branch_family (G := G) (r := r) law (fun s => d s.2) (sparse _ _ lim) (fun s => m s.2)


theorem joint_sparsity [Finite I] [Finite A] (h : LadderBook L) (F : GraphCode L I A)
    (V : ∀ (X : Type) (D : StructureOn L X), Gamma h X D → Display F B D)
    (sparse : ∀ X D d, SparseDisplay (V X D d)) (r : ℕ) :
    ∃ b, ∀ X D d, ¬ CliqueMinor (VisibleEdge (V X D d).graph) r b := by
  obtain ⟨b,ban⟩ := projected_sparsity Unit h F V sparse r
  exact ⟨b,fun X D d m => ban X D d (ordinary_projection m)⟩

end SparseFO
