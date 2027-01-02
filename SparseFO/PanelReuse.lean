module
public import SparseFO.PanelLogic

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} {K : Structures L} {A : Bare L Unit → Prop} {X I J : Type}
  {D : StructureOn L X} {R T : Signal L I}

theorem panel_covers {u : Bare L Unit} (h : A u) :
    ∀ᶠ s : Panel K A in atTop, ∀ (X : Type) (D : StructureOn L X) x,
      InsideTag D u x → InsideTag D (PanelView s).dom x := by
  filter_upwards [eventually_ge_atTop (({⟨u,h⟩},∅,∅) : Panel K A)] with s hs
  exact fun _ _ _ => panel_inside (h := h) (hs.1 (mem_singleton_self _))

theorem read_bounded [Finite J] {F : Signal L (J ⊕ I)} (h : Readable K A F)
    {u : J → Bare L Unit} (tags : ∀ j, A (u j))
    (typed : ∀ X D, K X D → ∀ a v, F X D (Sum.elim a v) → InRoles D u a) :
    Readable K A (fun X D v => ∃ a, F X D (Sum.elim a v)) := by
  apply read_block h
  filter_upwards [eventually_all.mpr fun j => panel_covers (K := K) (tags j)] with s hs
  exact fun _ _ m _ _ t j => hs j _ _ _ (typed _ _ m _ _ t j)

theorem panel_larger (s : Panel K A) :
    ∀ᶠ t : Panel K A in atTop, ∀ (X : Type) (D : StructureOn L X) x,
      InsideTag D (PanelView s).dom x → InsideTag D (PanelView t).dom x := by
  filter_upwards [eventually_ge_atTop s] with t ht
  intro X D x h
  obtain ⟨i,g⟩ := (any_test _ D (Point x)).mp h
  exact panel_inside (s := t) (u := (LabelAt s.1 i).val) (h := (LabelAt s.1 i).property)
    (ht.1 ((Fintype.equivFin ↥s.1).symm i).property) g

/-- A formula from one summand can be used again after adjoining any
other finitely many sorts. Its quantifiers retain the original domain. -/
theorem panel_reuse (s : Panel K A) {P : Type} (p : RealFO (PanelLang s) P I) :
    Readable K A (fun _ D => RealSat D (Relative (PanelView s) p) (fun _ => ∅)) := by
  induction p with
  | eq i j => exact read_eq i j
  | atom b f =>
    rcases b with (⟨i,j⟩|⟨i,j,k⟩)
    · apply read_congr (read_one (LabelAt s.2.1 i) (f j))
      intro X D _ v
      have e : (fun _ => ∅ : Empty → Finset X) = Empty.elim := funext fun z => z.elim
      simp only [InsideTag,Interp,Relative,RealSat,PanelView,Sum.elim_inl,comp_def,e]; rfl
    apply read_congr (read_link (LabelAt s.2.2 i).property (f j) (f k))
    intro X D _ v
    have e : (fun _ => ∅ : Empty → Finset X) = Empty.elim := funext fun z => z.elim
    simp only [Interp,Relative,RealSat,PanelView,Sum.elim_inr,comp_def,e]
    apply iff_of_eq
    apply congrArg (RealSat _ _ _)
    funext z; cases z <;> rfl
  | mark _ i =>
    exact read_congr (read_not (read_eq i i)) (by intros; simp [Relative,RealSat])
  | neg _ ih => exact read_not ih
  | conj _ _ ih jh => exact read_and ih jh
  | allOf _ ih => exact read_all ih
  | subst _ f _ ih => exact read_pre ih f
  | @ex P I J _ p ih =>
    have hd : Readable K A (fun X D (v : J ⊕ I → X) =>
        ∀ j, InsideTag D (PanelView s).dom (v (.inl j))) :=
      read_all (F := fun j X D (v : J ⊕ I → X) => InsideTag D (PanelView s).dom (v (.inl j)))
        fun j => read_one (PanelView s).dom (Sum.inl j)
    apply read_congr (read_block (read_and hd ih) ?_)
    · intro X D _ v
      have e : (fun _ => ∅ : Empty → Finset X) = Empty.elim := funext fun z => z.elim
      simp only [InsideTag,Interp,Relative,RealSat,comp_def,Sum.elim_inl,e]
    filter_upwards [panel_larger s] with t ht
    exact fun _ _ _ _ _ e j => ht _ _ _ (e.1 j)

theorem panel_read (s : Panel K A) (p : Bare (PanelLang s) I) :
    Readable K A (Field (Relative (PanelView s) p)) := by
  apply read_congr (panel_reuse s p)
  intro X D _ v
  rw [show (fun _ => ∅ : Empty → Finset X) = Empty.elim from funext fun z => z.elim]
  rfl

theorem panel_sparse (s : Panel K A) (m : K X D) :
    NoBicliques (Records (PanelBook s) D) := by
  intro i
  obtain ⟨n,g⟩ := (LabelAt s.2.2 i).property
  refine ⟨n,?_⟩
  rintro ⟨a,b,ia,ib,t⟩
  apply g X D m
  refine ⟨a,b,ia,ib,fun j k => ?_⟩
  have e : (fun l : Fin 2 => if l = 0 then a j else b k) ∘ AtTwo 0 1 = AtTwo (a j) (b k) :=
    by funext z; cases z <;> rfl
  have q := t j k
  simp only [Records,PanelBook,PanelView,Sum.elim_inr,Interp,RealSat,comp_id,e] at q
  exact q

end
end SparseFO
