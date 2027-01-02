module
public import SparseFO.ReaderCheck

@[expose] public section
open Function
namespace SparseFO

variable {L : ℕ → Type} {I A U B X : Type} [DecidableEq I] [Finite A]
    {P : SortBook L I A} {D : StructureOn L X}

def BookEqual (P : SortBook L I A) (i j : I) : Bare L (A ⊕ A) :=
  .conj (QConst (i = j)) (.conj (.subst id Sum.inl (QDom P i))
    (.conj (.subst id Sum.inr (QDom P j)) (QSame P i Sum.inl Sum.inr)))

theorem book_equal (P : SortBook L I A) (D : StructureOn L X) (i j : I) (a b : A → X) :
    Interp D (BookEqual P i j) (Sum.elim a b) ↔
      ∃ x, PresentsNode P D i a x ∧ PresentsNode P D j b x := by
  change (Interp D (QConst (i = j)) (Sum.elim a b) ∧ LiveCode P D i a ∧
    LiveCode P D j b ∧ Interp D (QSame P i Sum.inl Sum.inr) (Sum.elim a b)) ↔ _
  rw [q_const,q_same]
  constructor
  · rintro ⟨rfl,h,g,e⟩
    exact ⟨_,⟨h,rfl⟩,⟨g,congrArg (Sigma.mk i) (Subtype.ext e.symm)⟩⟩
  rintro ⟨x,⟨h,rfl⟩,⟨g,e⟩⟩
  have u : j = i := congrArg Sigma.fst e
  subst j
  exact ⟨rfl,h,g,congrArg (fun z : QNode P D => z.2.val) e.symm⟩

def BookBinary (p : QExpr P TwoRoles) (i j : I) : Bare L (A ⊕ A) :=
  .subst id (fun t => Sum.elim (fun _ => .inl t.2) (fun _ => .inr t.2) t.1)
    (p.code (AtTwo i j))

theorem book_binary_at (p : QExpr P TwoRoles) {i j : I} {a b : A → X}
    {x y : QNode P D} (u : PresentsNode P D i a x) (v : PresentsNode P D j b y) :
    Interp D (BookBinary p i j) (Sum.elim a b) ↔ QBinary p D x y := by
  let f : TwoRoles × A → A ⊕ A :=
    fun t => Sum.elim (fun _ => .inl t.2) (fun _ => .inr t.2) t.1
  exact p.sound D (AtTwo i j) (Sum.elim a b ∘ f) (AtTwo x y)
    (by rintro (_|_); exact u; exact v)

def QEither {V : Type} (p q : QExpr P V) : QExpr P V where
  code t := .neg (.conj (.neg (p.code t)) (.neg (q.code t)))
  run D v := p.run D v ∨ q.run D v
  sound D t w v h := by
    change ¬ (¬ Interp D (p.code t) w ∧ ¬ Interp D (q.code t) w) ↔ _
    rw [p.sound _ _ _ _ h,q.sound _ _ _ _ h]
    tauto

variable (F : Description L I A U B) [Finite B]

def QEdge : QExpr F.book TwoRoles :=
  QAnd (QNot (QEqual (.inl ()) (.inr ()))) (QNot (QAll fun b =>
    QNot (QEither (PairExpr F b) (QRename (PairExpr F b) Sum.swap))))

theorem q_edge (D : StructureOn L X) (x y : QNode F.book D) :
    QBinary (QEdge F) D x y ↔ VisibleEdge (QFacts F D) x y := by
  refine and_congr Iff.rfl ?_
  change (¬ ∀ b, ¬ ((PairExpr F b).run D (AtTwo x y) ∨
    (PairExpr F b).run D (AtTwo x y ∘ Sum.swap))) ↔ _
  rw [show AtTwo x y ∘ Sum.swap = AtTwo y x by funext j; cases j <;> rfl]
  simp only [not_forall,not_not]
  exact Iff.rfl

def DescriptionCode : GraphCode L I A := ⟨BookEqual F.book,BookBinary (QEdge F)⟩

def DescriptionDisplay (D : StructureOn L X) : Display (DescriptionCode F) B D where
  sort := QFiber F.book D
  graph := ⟨Empty.elim,(QFacts F D).binary,Empty.elim⟩
  presents := PresentsNode F.book D
  onto x := ⟨x.1,code_onto F.book x⟩
  single _ _ _ _ := code_single F.book
  equal := book_equal F.book D
  edge _ _ _ _ x y u v := (book_binary_at (QEdge F) u v).trans (q_edge F D x y)

variable [Finite I] [Finite U] [Finite (PositiveSymbols L)]

theorem sparse_passing (ok : Interp D (LocalOK F) Empty.elim) :
    SparseDisplay (DescriptionDisplay F D) := by
  have pass := (local_ok F D).mp ok
  refine ⟨fun b => ⟨_,pass.ban b⟩,?_⟩
  intro M el
  obtain ⟨C,h,allow⟩ := sorts_allowed F ok.1 el
  exact ⟨C,book_links h,allow,fun x y b => book_binary h (PairExpr F b) x y⟩

theorem passing_exclusion (h : LadderBook L) (R : Type) [Finite R] (r : ℕ) :
    ∃ n, ∀ (X : Type) (D : StructureOn L X), Gamma h X D → Interp D (LocalOK F) Empty.elim →
      ¬ ProjectedMinor (VisibleEdge (QFacts F D)) R r n := by
  by_contra! bad
  choose X D mem ok minor using bad
  let W := fun s : TrialStage => X s.2
  let H : ∀ s, StructureOn L (W s) := fun s => D s.2
  let G : ∀ s, Display (DescriptionCode F) B (H s) := fun s => DescriptionDisplay F (H s)
  obtain ⟨u,law⟩ := index_limit Unit Blocks
  let _ : ∀ w : TrialPlace, Nonempty (FamilyAt W w) := fun w => (mem w.stage.2).1
  have pass : Interp (HistoryModel H u) (LocalOK F) Empty.elim := by
    have e : (Empty.elim : Empty → HistAmbient W u) =
        EmbedTuple (W := FamilyAt W) u (fun _ => Empty.elim) := funext fun j => j.elim
    rw [e]
    exact (interp_limit (W := FamilyAt W) (D := fun w => H w.stage) u _ _).mpr
      (Filter.Eventually.of_forall fun w => ok w.stage.2)
  exact no_branch_family (G := G) (P := R) (h := h) (r := r) law (fun s => mem s.2)
    (sparse_passing F pass) (fun s => minor s.2)

end SparseFO
