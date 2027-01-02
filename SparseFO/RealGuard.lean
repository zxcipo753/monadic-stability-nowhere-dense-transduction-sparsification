module
public import SparseFO.PoolFormation

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J : Type} {n m : ℕ}
    {D : PoolData L X}

variable [∀ k, Countable (L k)] (A : ∀ o, StructureOn L (X o)) (j : ℕ → PoolJob)

theorem real_guard {P : Type} (p : RealFO L P I) :
    ∃ q : Bare (PoolLang L) I, ∀ o a,
      Interp (WholePool A j o) q (Sum.inl ∘ a) ↔ RealSat (A o) p (fun _ => ∅) a := by
  induction p with
  | eq i l => exact ⟨.eq i l,fun _ _ => Sum.inl.injEq _ _ |>.to_iff⟩
  | atom r f => exact ⟨.subst id f (GroundRel _ r),fun o a => ground_rel A j o _ r (a ∘ f)⟩
  | mark => exact ⟨.neg (.allOf (I := Empty) Empty.elim),by simp [Interp, RealSat]⟩
  | neg _ h =>
    obtain ⟨q,e⟩ := h
    exact ⟨.neg q,fun o v => not_congr (e o v)⟩
  | conj _ _ h g =>
    obtain ⟨q,e⟩ := h
    obtain ⟨r,t⟩ := g
    exact ⟨.conj q r,fun o v => and_congr (e o v) (t o v)⟩
  | allOf _ h =>
    choose q e using h
    exact ⟨.allOf q,fun o v => forall_congr' fun i => e i o v⟩
  | subst _ f _ h =>
    obtain ⟨q,e⟩ := h
    exact ⟨.subst id f q,fun o v => e o (v ∘ f)⟩
  | @ex P I J _ p h =>
    obtain ⟨q,e⟩ := h
    refine ⟨.ex (.conj (.allOf fun i : J => .subst id (fun _ => .inl i) (GroundTag L)) q),?_⟩
    intro o v
    have t (a : J → X o) : Sum.elim (Sum.inl ∘ a) (Sum.inl ∘ v) =
        (Sum.inl ∘ Sum.elim a v : J ⊕ I → UniverseAt (X o)) := by funext i; cases i <;> rfl
    constructor
    · rintro ⟨a,g,b⟩
      choose w hw using fun i => (ground_tag A j o (a i)).mp (g i)
      refine ⟨w,(e o _).mp ?_⟩
      rw [← t,show Sum.inl ∘ w = a from funext fun i => (hw i).symm]
      exact b
    rintro ⟨w,b⟩
    refine ⟨Sum.inl ∘ w,fun i => (ground_tag A j o _).mpr ⟨_,rfl⟩,?_⟩
    change Interp _ q (Sum.elim (Sum.inl ∘ w) (Sum.inl ∘ v))
    rw [t]
    exact (e o _).mpr b

theorem real_block (I : Type) [Finite I] :
    FamilyTest (WholePool A j) (fun _ (v : I → _) => ∃ a, Sum.inl ∘ a = v) := by
  apply ft_congr (ft_all (fun i : I =>
    ft_pre (ft_test (WholePool A j) (GroundTag L)) (fun _ => i)))
  intro o v
  constructor
  · intro h
    choose w e using fun i => (ground_tag A j o (v i)).mp (h i)
    exact ⟨w,funext fun i => (e i).symm⟩
  rintro ⟨a,rfl⟩ i
  exact (ground_tag A j o _).mpr ⟨_,rfl⟩

end
end SparseFO
