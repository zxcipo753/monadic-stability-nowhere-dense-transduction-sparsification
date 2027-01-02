module
public import SparseFO.Host
public import SparseFO.MinorTests

@[expose] public section
open Function
namespace SparseFO

/-- All representatives have the same padded width. On the real tag
the domain and equality are fixed, independently of the other tests. -/
structure SortBook (L : ℕ → Type) (I A : Type) where
  real : I
  first : A
  domain : I → Bare L A
  kernel : I → Bare L (A ⊕ A)

variable {L : ℕ → Type} {I A V J W X : Type} {D : StructureOn L X}

def QImp (p q : Bare L V) : Bare L V := .neg (.conj p (.neg q))
def QIff (p q : Bare L V) : Bare L V := .conj (QImp p q) (QImp q p)
def QEvery [Finite V] (p : Bare L V) : Bare L Empty :=
  .neg (.ex (I := V) (.neg (.subst id Sum.inl p)))

theorem q_imp (D : StructureOn L X) (p q : Bare L V) (v : V → X) :
    Interp D (QImp p q) v ↔ (Interp D p v → Interp D q v) := by
  change ¬ (_ ∧ ¬ _) ↔ _
  tauto

theorem q_iff (D : StructureOn L X) (p q : Bare L V) (v : V → X) :
    Interp D (QIff p q) v ↔ (Interp D p v ↔ Interp D q v) := by
  exact (and_congr (q_imp D p q v) (q_imp D q p v)).trans iff_iff_implies_and_implies.symm

theorem q_every [Finite V] (D : StructureOn L X) (p : Bare L V) :
    Interp D (QEvery p) Empty.elim ↔ ∀ v, Interp D p v := by
  change (¬ ∃ v, ¬ Interp D p v) ↔ _
  simp

variable [DecidableEq I] [Finite A] (P : SortBook L I A)

def QDom (i : I) : Bare L A :=
  if i = P.real then .allOf (fun j => .eq j P.first) else P.domain i

omit [Finite A] in
def QKernel (i : I) : Bare L (A ⊕ A) :=
  if i = P.real then .eq (.inl P.first) (.inr P.first) else P.kernel i

def LiveCode (D : StructureOn L X) (i : I) (v : A → X) := Interp D (QDom P i) v

def CodeRow (D : StructureOn L X) (i : I) (a b : A → X) :=
  LiveCode P D i b ∧ Interp D (QKernel P i) (Sum.elim a b)

def QFiber (D : StructureOn L X) (i : I) :=
  {r : (A → X) → Prop // ∃ a, LiveCode P D i a ∧ CodeRow P D i a = r}

abbrev QNode (D : StructureOn L X) := Σ i, QFiber P D i

def QMk (D : StructureOn L X) (i : I) (a : A → X) (h : LiveCode P D i a) : QNode P D :=
  ⟨i,CodeRow P D i a,a,h,rfl⟩

def PresentsNode (D : StructureOn L X) (i : I) (a : A → X) (x : QNode P D) :=
  ∃ h, QMk P D i a h = x

theorem code_onto (x : QNode P D) : ∃ a, PresentsNode P D x.1 a x := by
  rcases x with ⟨i,r,a,h,rfl⟩
  exact ⟨a,h,rfl⟩

theorem code_single {i : I} {a : A → X} {x y : QNode P D}
    (h : PresentsNode P D i a x) (g : PresentsNode P D i a y) : x = y := by
  obtain ⟨_,rfl⟩ := h
  obtain ⟨_,rfl⟩ := g
  rfl

theorem real_code (D : StructureOn L X) (x : X) : LiveCode P D P.real (fun _ => x) := by
  unfold LiveCode QDom
  rw [ite_eq_left rfl]
  exact fun _ => rfl

def QReal (D : StructureOn L X) (x : X) := QMk P D P.real (fun _ => x) (real_code P D x)

theorem real_inj (D : StructureOn L X) : Injective (QReal P D) := by
  intro x y eq
  have e : CodeRow P D P.real (fun _ => x) = CodeRow P D P.real (fun _ => y) := by
    exact congrArg (fun z : QNode P D => z.2.val) eq
  have h : CodeRow P D P.real (fun _ => x) (fun _ => y) := by
    rw [e]
    exact ⟨real_code P D y, by rw [QKernel,ite_eq_left rfl]; exact rfl⟩
  have t := h.2
  rw [QKernel,ite_eq_left rfl] at t
  exact t

theorem real_range (x : QNode P D) : x.1 = P.real ↔ ∃ a, QReal P D a = x := by
  constructor
  · rcases x with ⟨i,r,a,h,rfl⟩
    change i = P.real → _
    rintro rfl
    have same : a = fun _ => a P.first := by
      unfold LiveCode QDom at h
      rw [ite_eq_left rfl] at h
      exact funext h
    exact ⟨a P.first,congrArg (Sigma.mk P.real) (Subtype.ext (congrArg (CodeRow P D P.real) same.symm))⟩
  rintro ⟨a,rfl⟩
  rfl

def QSame (i : I) (a b : A → V) : Bare L V :=
  .neg (.ex (I := A) (.neg (QIff
    (.conj (.subst id Sum.inl (QDom P i))
      (.subst id (Sum.elim (Sum.inr ∘ a) Sum.inl) (QKernel P i)))
    (.conj (.subst id Sum.inl (QDom P i))
      (.subst id (Sum.elim (Sum.inr ∘ b) Sum.inl) (QKernel P i))))))

theorem q_same (D : StructureOn L X) (i : I) (a b : A → V) (v : V → X) :
    Interp D (QSame P i a b) v ↔ CodeRow P D i (v ∘ a) = CodeRow P D i (v ∘ b) := by
  let t := fun c : A → V => RealFO.conj (.subst id Sum.inl (QDom P i))
    (.subst id (Sum.elim (Sum.inr ∘ c) Sum.inl) (QKernel P i))
  have eq (c : A → V) (w : A → X) :
      Interp D (t c) (Sum.elim w v) ↔ CodeRow P D i (v ∘ c) w := by
    apply and_congr Iff.rfl
    change Interp D (QKernel P i) (Sum.elim w v ∘ Sum.elim (Sum.inr ∘ c) Sum.inl) ↔ _
    rw [show Sum.elim w v ∘ Sum.elim (Sum.inr ∘ c) Sum.inl = Sum.elim (v ∘ c) w by
      funext j; cases j <;> rfl]
  change (¬ ∃ w, ¬ Interp D (QIff (t a) (t b)) (Sum.elim w v)) ↔ _
  simp only [not_exists,not_not,q_iff,eq,funext_iff,eq_iff_iff]

def KernelCheck [Finite I] : Bare L Empty :=
  .allOf fun i => QEvery (QImp
    (.conj (.subst id Sum.inl (QDom P i)) (.subst id Sum.inr (QDom P i)))
    (QIff (QKernel P i) (QSame P i Sum.inl Sum.inr)))

def ValidKernels (D : StructureOn L X) :=
  ∀ i a b, LiveCode P D i a → LiveCode P D i b →
    (Interp D (QKernel P i) (Sum.elim a b) ↔ CodeRow P D i a = CodeRow P D i b)

theorem kernel_check [Finite I] (D : StructureOn L X) :
    Interp D (KernelCheck P) Empty.elim ↔ ValidKernels P D := by
  unfold KernelCheck Interp
  rw [RealSat]
  change (∀ i, Interp D _ Empty.elim) ↔ _
  simp only [q_every,q_imp,q_iff,q_same]
  constructor
  · exact fun h i a b u v => h i (Sum.elim a b) ⟨u,v⟩
  intro h i v t
  have e : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by funext j; cases j <;> rfl
  exact (e ▸ h i (v ∘ Sum.inl) (v ∘ Sum.inr) t.1 t.2 : _)

end SparseFO
