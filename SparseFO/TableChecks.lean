module
public import SparseFO.QuotedTests

@[expose] public section
open Function
namespace SparseFO

variable {L : ℕ → Type} {I A J V X : Type} [DecidableEq I] [Finite A]
    {P : SortBook L I A} {D : StructureOn L X}

theorem shows_tags {t : V → I} {w : V × A → X} {v : V → QNode P D}
    (h : Shows P D t w v) : t = fun j => (v j).1 := by
  funext i
  exact congrArg Sigma.fst (h i).choose_spec

theorem shows_change {t : V → I} {a b : V × A → X} {v : V → QNode P D}
    (h : Shows P D t a v) :
    Shows P D t b v ↔ LegalVec P D t b ∧
      ∀ j, CodeRow P D (t j) (a ∘ Prod.mk j) = CodeRow P D (t j) (b ∘ Prod.mk j) := by
  constructor
  · intro g
    exact ⟨shows_live g, fun j => congrArg (fun z : QNode P D => z.2.val)
      ((h j).choose_spec.trans (g j).choose_spec.symm)⟩
  rintro ⟨live,e⟩ j
  exact ⟨live j,(congrArg (Sigma.mk (t j)) (Subtype.ext (e j).symm)).trans (h j).choose_spec⟩

variable [Finite V]

def QLift (P : SortBook L I A) (f : RawTable L I A V) : QExpr P V where
  code t := .ex (I := V × A) (.conj (.subst id Sum.inl (QLegal P t))
    (.conj (.allOf fun j => QSame P (t j) (Sum.inr ∘ Prod.mk j) (Sum.inl ∘ Prod.mk j))
      (.subst id Sum.inl (f t))))
  run D v := ∃ t w, Shows P D t w v ∧ Interp D (f t) w
  sound := by
    intro X D t w v h
    have e (b : V × A → X) :
        (LegalVec P D t b ∧ ((∀ j, Interp D (QSame P (t j)
          (Sum.inr ∘ Prod.mk j) (Sum.inl ∘ Prod.mk j)) (Sum.elim b w)) ∧
          Interp D (f t) b)) ↔ Shows P D t b v ∧ Interp D (f t) b := by
      simp only [q_same,shows_change h,and_assoc]
      rfl
    constructor
    · rintro ⟨b,hb⟩
      exact ⟨t,b,(e b).mp hb⟩
    rintro ⟨s,b,g,k⟩
    have eq := (shows_tags g).trans (shows_tags h).symm
    subst s
    exact ⟨b,(e b).mpr ⟨g,k⟩⟩

def InvariantTable (P : SortBook L I A) (D : StructureOn L X) (f : RawTable L I A V) :=
  ∀ t w v, Shows P D t w v → (Interp D (f t) w ↔ (QLift P f).run D v)

variable [Finite I]

def InvarianceCheck (P : SortBook L I A) (f : RawTable L I A V) : Bare L Empty :=
  .allOf fun t => QEvery (QImp (QLegal P t) (QIff (f t) ((QLift P f).code t)))

theorem invariance_check (P : SortBook L I A) (D : StructureOn L X) (f : RawTable L I A V) :
    Interp D (InvarianceCheck P f) Empty.elim ↔ InvariantTable P D f := by
  change (∀ t, Interp D (QEvery (QImp (QLegal P t) (QIff (f t) ((QLift P f).code t)))) Empty.elim) ↔ _
  simp only [q_every,q_imp,q_iff]
  constructor
  · intro g t w v h
    exact (g t w (shows_live h)).trans ((QLift P f).sound _ _ _ _ h)
  intro g t w l
  obtain ⟨v,h⟩ := live_shows (P := P) (D := D) (t := t) (w := w) l
  exact (g t w v h).trans ((QLift P f).sound _ _ _ _ h).symm

def QBinary (p : QExpr P TwoRoles) (D : StructureOn L X) (x y : QNode P D) :=
  p.run D (AtTwo x y)

def QDistinct {n : ℕ} (f : Fin n → J) : QExpr P J :=
  QAll fun d : Different n => QNot (QEqual (f d.val.1) (f d.val.2))

omit [Finite I] in
theorem q_distinct {n : ℕ} (f : Fin n → J) (v : J → QNode P D) :
    (QDistinct f).run D v ↔ Injective (v ∘ f) := by
  constructor
  · intro h i j e
    exact Classical.byContradiction fun ne => h ⟨(i,j),ne⟩ e
  exact fun h d eq => d.property (h eq)

def QBan (p : QExpr P TwoRoles) (s : ℕ) : Bare L Empty :=
  QFor (QIf (QAnd (QDistinct (n := s) Sum.inl) (QDistinct (n := s) Sum.inr))
    (QNot (QAll fun i => QAll fun j => QRename p (AtTwo (.inl i) (.inr j)))))

theorem q_ban (p : QExpr P TwoRoles) (D : StructureOn L X) (s : ℕ) :
    Interp D (QBan p s) Empty.elim ↔ ¬ RectangleOf (QBinary p D) s := by
  rw [QBan,q_for]
  have e (v : Fin s ⊕ Fin s → QNode P D) (i j : Fin s) :
      v ∘ AtTwo (.inl i) (.inr j) = AtTwo (v (.inl i)) (v (.inr j)) := by
    funext k; cases k <;> rfl
  constructor
  · rintro h ⟨a,b,ia,ib,yes⟩
    apply h (Sum.elim a b) ⟨(q_distinct Sum.inl _).mpr ia,(q_distinct Sum.inr _).mpr ib⟩
    intro i j
    change p.run D (Sum.elim a b ∘ AtTwo (.inl i) (.inr j))
    rw [e]
    exact yes i j
  intro h v t hit
  apply h
  refine ⟨v ∘ Sum.inl,v ∘ Sum.inr,(q_distinct _ _).mp t.1,(q_distinct _ _).mp t.2,?_⟩
  intro i j
  change p.run D (AtTwo (v (.inl i)) (v (.inr j)))
  rw [← e]
  exact hit i j

end SparseFO
