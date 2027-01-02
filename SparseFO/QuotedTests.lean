module
public import SparseFO.QuotientBook

@[expose] public section
open Function
namespace SparseFO
variable {L : ℕ → Type} {I A J V W X : Type} [DecidableEq I] [Finite A]
    {P : SortBook L I A} {D : StructureOn L X}

abbrev RawTable (L : ℕ → Type) (I A V : Type) := (V → I) → Bare L (V × A)

def Shows (P : SortBook L I A) (D : StructureOn L X) (t : V → I)
    (w : V × A → X) (v : V → QNode P D) :=
  ∀ j, PresentsNode P D (t j) (fun a => w (j,a)) (v j)

theorem shows_onto (v : V → QNode P D) : ∃ t w, Shows P D t w v := by
  choose w h using fun j => code_onto P (v j)
  exact ⟨fun j => (v j).1,fun z => w z.1 z.2,h⟩

def LegalVec (P : SortBook L I A) (D : StructureOn L X) (t : V → I)
    (w : V × A → X) := ∀ j, LiveCode P D (t j) (fun a => w (j,a))

def QLegal (P : SortBook L I A) [Finite V] (t : V → I) : Bare L (V × A) :=
  .allOf fun j => .subst id (Prod.mk j) (QDom P (t j))

theorem shows_live {t : V → I} {w : V × A → X} {v : V → QNode P D}
    (h : Shows P D t w v) : LegalVec P D t w :=
  fun j => (h j).choose

theorem live_shows {t : V → I} {w : V × A → X} (h : LegalVec P D t w) :
    ∃ v, Shows P D t w v :=
  ⟨fun j => QMk P D (t j) (fun a => w (j,a)) (h j),fun _ => ⟨_,rfl⟩⟩

/-- A formula over the disjoint union, with its real translation.
Each tag assignment selects a finite family of formulas. -/
structure QExpr (P : SortBook L I A) (V : Type) where
  code : RawTable L I A V
  run : ∀ {X : Type} (D : StructureOn L X), (V → QNode P D) → Prop
  sound : ∀ {X : Type} (D : StructureOn L X) t w v, Shows P D t w v →
    (Interp D (code t) w ↔ run D v)

def QRename (p : QExpr P V) (f : V → W) : QExpr P W where
  code t := .subst id (Prod.map f id) (p.code (t ∘ f))
  run D v := p.run D (v ∘ f)
  sound D t w v h := p.sound D (t ∘ f) (w ∘ Prod.map f id) (v ∘ f) (fun i => h (f i))

def QNot (p : QExpr P V) : QExpr P V where
  code t := .neg (p.code t)
  run D v := ¬ p.run D v
  sound D t w v h := not_congr (p.sound D t w v h)

def QAnd (p q : QExpr P V) : QExpr P V where
  code t := .conj (p.code t) (q.code t)
  run D v := p.run D v ∧ q.run D v
  sound D t w v h := and_congr (p.sound D t w v h) (q.sound D t w v h)

def QIf (p q : QExpr P V) : QExpr P V where
  code t := QImp (p.code t) (q.code t)
  run D v := p.run D v → q.run D v
  sound D t w v h := (q_imp D _ _ w).trans (imp_congr (p.sound D t w v h) (q.sound D t w v h))

def QAll [Finite J] (f : J → QExpr P V) : QExpr P V where
  code t := .allOf (fun i => (f i).code t)
  run D v := ∀ i, (f i).run D v
  sound D t w v h := forall_congr' fun i => (f i).sound D t w v h

def QConst (b : Prop) [Decidable b] : Bare L V :=
  let p := RealFO.allOf (L := L) (P := Empty) (V := V) (I := Empty) Empty.elim
  if b then p else .neg p

theorem q_const (b : Prop) [Decidable b] (D : StructureOn L X) (v : V → X) :
    Interp D (QConst b) v ↔ b := by
  by_cases e : b <;> simp [QConst,e,Interp,RealSat]

def QTag (j : V) (i : I) : QExpr P V where
  code t := QConst (t j = i)
  run D v := (v j).1 = i
  sound D t w v h := by
    rw [q_const]
    obtain ⟨_,e⟩ := h j
    rw [← e]
    rfl

def QEqual (j k : V) : QExpr P V where
  code t := .conj (QConst (t j = t k)) (QSame P (t j) (Prod.mk j) (Prod.mk k))
  run D v := v j = v k
  sound D t w v h := by
    apply (and_congr (q_const _ D w) (q_same P D _ _ _ w)).trans
    obtain ⟨hj,ej⟩ := h j
    obtain ⟨hk,ek⟩ := h k
    rw [← ej,← ek]
    constructor
    · generalize t j = a at *
      generalize t k = b at *
      rintro ⟨rfl,e⟩
      exact congrArg (Sigma.mk _) (Subtype.ext e)
    intro e
    exact ⟨congrArg Sigma.fst e,by
      have eq := congrArg (fun z : QNode P D => z.2.val) e
      change CodeRow P D (t j) _ = CodeRow P D (t k) _ at eq
      rw [← show t j = t k from congrArg Sigma.fst e] at eq
      exact eq⟩

def QJoin : (J ⊕ V) × A → (J × A) ⊕ (V × A)
  | (.inl i,a) => .inl (i,a)
  | (.inr i,a) => .inr (i,a)

variable [Finite I]

def QSome [Finite J] (p : QExpr P (J ⊕ V)) : QExpr P V where
  code t := .neg (.allOf fun s : J → I => .neg (.ex (I := J × A)
    (.conj (.subst id Sum.inl (QLegal P s)) (.subst id QJoin (p.code (Sum.elim s t))))))
  run D v := ∃ u, p.run D (Sum.elim u v)
  sound := by
    intro X D t w v h
    have e (s : J → I) (a : J × A → X) (u : J → QNode P D) (hu : Shows P D s a u) :
        Interp D (p.code (Sum.elim s t)) (Sum.elim a w ∘ QJoin) ↔ p.run D (Sum.elim u v) :=
      p.sound _ _ _ _ (by rintro (i|i); exact hu i; exact h i)
    change (¬ ∀ s, ¬ ∃ a, LegalVec P D s a ∧
      Interp D (p.code (Sum.elim s t)) (Sum.elim a w ∘ QJoin)) ↔ _
    simp only [not_forall,not_not]
    constructor
    · rintro ⟨s,a,ok,g⟩
      obtain ⟨u,hu⟩ := live_shows ok
      exact ⟨u,(e s a u hu).mp g⟩
    rintro ⟨u,g⟩
    obtain ⟨s,a,hu⟩ := shows_onto u
    exact ⟨s,a,shows_live hu,(e s a u hu).mpr g⟩

def QFor [Finite J] (p : QExpr P J) : Bare L Empty :=
  .allOf fun s => QEvery (QImp (QLegal P s) (p.code s))

theorem q_for [Finite J] (p : QExpr P J) (D : StructureOn L X) :
    Interp D (QFor p) Empty.elim ↔ ∀ v, p.run D v := by
  change (∀ s, Interp D (QEvery (QImp (QLegal P s) (p.code s))) Empty.elim) ↔ _
  simp only [q_every,q_imp]
  constructor
  · intro g v
    obtain ⟨t,w,h⟩ := shows_onto v
    exact (p.sound _ _ _ _ h).mp (g t w (shows_live h))
  intro g t w hw
  obtain ⟨v,h⟩ := live_shows (P := P) (D := D) (t := t) (w := w) hw
  exact (p.sound _ _ _ _ h).mpr (g v)

end SparseFO
