module
public import SparseFO.CoreVocabulary

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {P X : Type} {w h : ℕ} {K : GraphOrderClass}

theorem support_identity (D : StructureOn (CoreLang P w) X) :
    AtPair D (TrimRows P w).edge = PairedEdges D (BaseFormula P w) (CapFormula P w) := by
  funext x y
  apply propext
  unfold AtPair TrimRows
  simp only [plus_bit]
  unfold PairedEdges AtPair
  have e (p : Bare (CoreLang P w) TwoRoles) :
      RealSat D (EdgeInstance p (.inr ()) (.inl ())) (fun _ => ∅) (AtTwo x y) ↔
        RealSat D p (fun _ => ∅) (AtTwo y x) := by
    rw [show (fun _ : Empty => (∅ : Finset X)) = Empty.elim from funext fun i => i.elim]
    have q := edge_instance D p (.inr ()) (.inl ()) (AtTwo x y)
    unfold Interp AtPair at q
    rw [show (fun _ : Empty => (∅ : Finset X)) = Empty.elim from funext fun i => i.elim] at q
    exact q
  exact or_congr Iff.rfl (or_congr (e _) (or_congr Iff.rfl (e _)))

theorem trim_binary [Finite X] (E O : X → X → Prop) (h : ℕ) (c : X → Fin (w+1)) (M : P → Finset X)
    (x y : X) :
    (RowFacts (TrimRows P w) (CoreData E O h c M)).binary true x y ↔
      ShortOrder O (CoreAt O h) x y := by
  simp only [RowFacts,TrimRows,↓reduceIte,AtPair,plus_bit]
  exact or_congr (and_congr Iff.rfl (is_core E O h c M y)) (cap_pair E O h c M x y)

theorem core_supported (k : OrderedHosts K) :
    ∀ X D, CoreModels K P w h X D → SupportedFacts (TrimRows P w) D := by
  rintro X _ ⟨E,O,_,c,M,m,_,rfl⟩
  let D := CoreData E O h c M
  have z (x y : X) : AtPair D (TrimRows P w).edge x y ↔
      E x y ∨ E y x ∨ LastLink O (CoreAt O h) x y ∨ LastLink O (CoreAt O h) y x := by
    rw [support_identity,PairedEdges]
    exact or_congr Iff.rfl (or_congr Iff.rfl (or_congr (cap_pair _ _ _ _ _ _ _) (cap_pair _ _ _ _ _ _ _)))
  have o := k.order _ _ _ m
  constructor
  · constructor
    · intro x e
      have u := (k.simple _ _ _ m).1 x
      have no : ¬ LastLink O (CoreAt O h) x x := fun q => o.irrefl _ q.1
      exact (z x x).mp e |>.elim u (fun t => t.elim u (fun a => a.elim no no))
    intro x y e
    rw [z] at e ⊢
    tauto
  rintro (_|_) x y g
  · exact .inr (.inl ((z _ _).mpr (.inl g)))
  have p := (trim_binary E O h c M x y).mp g
  rcases p with ⟨a,b⟩|a
  · exact .inr (.inr ⟨(is_core _ _ _ _ _ _).mpr (core_down o a b),(is_core _ _ _ _ _ _).mpr b⟩)
  exact .inr (.inl ((z _ _).mpr (.inr (.inr (.inl a)))))

theorem core_sparse [Finite P] (k : OrderedHosts K) (nd : NowhereDense (ForgetOrder K))
    (r : ℕ) : ∃ n, ∀ X D, CoreModels K P w h X D → ¬ CliqueMinor (AtPair D (TrimRows P w).edge) r n := by
  obtain ⟨l,ban⟩ := nd 1
  let H := FiniteInputs (CoreModels K P w h)
  have old : ∀ X D, H X D → ¬ RectangleOf (AtPair D (BaseFormula P w)) l := by
    rintro X _ ⟨⟨E,O,_,c,M,a,_,rfl⟩,_⟩ g
    exact ban _ E ⟨O,a⟩ (rectangle_minor (k.simple _ _ _ a) l g)
  have link : ∀ X D, H X D → ¬ RectangleOf (AtPair D (CapFormula P w)) (h+2) := by
    rintro X _ ⟨⟨E,O,_,c,M,a,_,rfl⟩,_⟩ ⟨p,q,e,f,g⟩
    exact link_exclusion (k.order _ _ _ a) h ⟨p,q,e,f,fun i j => (cap_pair _ _ _ _ _ _ _).mp (g i j)⟩
  obtain ⟨n,t⟩ := weak_union (dependent_matrices (core_dependent k w h)) old link r
  refine ⟨n,fun X D m => ?_⟩
  rw [support_identity]
  exact t _ _ ⟨m,by obtain ⟨_,_,u,_⟩ := m; exact u⟩

end
end SparseFO
