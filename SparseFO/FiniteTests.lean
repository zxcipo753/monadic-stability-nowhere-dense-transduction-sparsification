module
public import SparseFO.FullAgreement
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO

/-- A small index type for formulas. Bound blocks and finite conjunctions
are indexed by natural numbers. -/
inductive Numbered (L : ℕ → Type) : ℕ → Type where
  | eq {n} (i j : Fin n) : Numbered L n
  | rel {n m} (r : L m) (v : Fin m → Fin n) : Numbered L n
  | neg {n} (p : Numbered L n) : Numbered L n
  | both {n} (p q : Numbered L n) : Numbered L n
  | list {n} (m : ℕ) (f : Fin m → Numbered L n) : Numbered L n
  | block {n} (m : ℕ) (p : Numbered L (m+n)) : Numbered L n

variable {L T : ℕ → Type} {X I P : Type} {n : ℕ}

def ExpandTest : {n : ℕ} → Numbered L n → Bare L (Fin n)
  | _,.eq i j => .eq i j
  | _,.rel r v => .atom r v
  | _,.neg p => .neg (ExpandTest p)
  | _,.both p q => .conj (ExpandTest p) (ExpandTest q)
  | _,.list _ f => .allOf fun i => ExpandTest (f i)
  | _,.block m p => .ex (I := Fin m) (.subst id finSumFinEquiv.symm (ExpandTest p))

theorem number_test (p : RealFO L P I) (g : I → Fin n) :
    ∃ q : Numbered L n, ∀ (X : Type) (D : StructureOn L X) (a : Fin n → X),
      RealSat D p (fun _ => ∅) (a ∘ g) ↔ Interp D (ExpandTest q) a := by
  induction p generalizing n with
  | eq i j => exact ⟨.eq (g i) (g j),fun _ _ _ => Iff.rfl⟩
  | atom r v => exact ⟨.rel r (g ∘ v),fun _ _ _ => Iff.rfl⟩
  | mark _ i => exact ⟨.neg (.eq (g i) (g i)),fun _ _ _ => by simp [RealSat,Interp,ExpandTest]⟩
  | neg _ ih =>
    obtain ⟨q,e⟩ := ih g
    exact ⟨.neg q,fun X D v => not_congr (e X D v)⟩
  | conj _ _ ih jh =>
    obtain ⟨q,e⟩ := ih g
    obtain ⟨r,t⟩ := jh g
    exact ⟨.both q r,fun X D v => and_congr (e X D v) (t X D v)⟩
  | @allOf _ _ J _ p ih =>
    let _ := Fintype.ofFinite J
    let e := Fintype.equivFin J
    choose q h using fun i => ih i g
    refine ⟨.list _ (q ∘ e.symm),fun X D a => ?_⟩
    simp only [ExpandTest,Interp,RealSat,comp_apply]
    exact ⟨fun t i => (h _ _ _ _).mp (t _),fun t i => (h _ _ _ _).mpr (by
      simpa [Interp] using t (e i))⟩
  | subst _ f _ ih => exact ih (g ∘ f)
  | @ex _ _ J _ p ih =>
    let _ := Fintype.ofFinite J
    let e := Fintype.equivFin J
    let f := finSumFinEquiv ∘ Sum.map e g
    obtain ⟨q,h⟩ := ih f
    refine ⟨.block (Fintype.card J) q,fun X D a => ?_⟩
    have eq (b : Fin (Fintype.card J) → X) :
        (Sum.elim b a ∘ finSumFinEquiv.symm) ∘ f = Sum.elim (b ∘ e) (a ∘ g) := by
      funext i; cases i <;> simp [f]
    have t (b) := h X D (Sum.elim b a ∘ finSumFinEquiv.symm)
    simp only [eq] at t
    simp only [ExpandTest,Interp,RealSat,comp_id]
    constructor
    · rintro ⟨b,hb⟩
      exact ⟨b ∘ e.symm,(t _).mp (by simpa [comp_assoc] using hb)⟩
    rintro ⟨b,hb⟩
    exact ⟨_,(t b).mpr hb⟩

noncomputable def FinTest [Fintype I] (q : Numbered L (Fintype.card I)) : Bare L I :=
  .subst id (Fintype.equivFin I).symm (ExpandTest q)

theorem all_tests [Fintype I] (p : RealFO L P I) :
    ∃ q : Numbered L (Fintype.card I), ∀ (X : Type) (D : StructureOn L X) (a : I → X),
      RealSat D p (fun _ => ∅) a ↔ Interp D (FinTest q) a := by
  let e := Fintype.equivFin I
  obtain ⟨q,g⟩ := number_test p e
  exact ⟨q,fun X D a => by simpa [Interp,FinTest,e,RealSat,comp_assoc] using g X D (a ∘ e.symm)⟩

abbrev BinaryCode (L : ℕ → Type) := Numbered L (Fintype.card TwoRoles)
def SmallCode (K : Structures L) (q : BinaryCode L) :=
  ∃ n, 0 < n ∧ ∀ (X : Type) (D : StructureOn L X), K X D →
    ¬ RectangleOf (AtPair D (FinTest q)) n

abbrev ExceptionCode (K : Structures L) (I : Type) :=
  {z : I × I × BinaryCode L // z.1 ≠ z.2.1 ∧ SmallCode K z.2.2}

variable {K : Structures L} {D : StructureOn L X} {x : I → X}

def Exceptional (D : StructureOn L X) (x : I → X) (e : ExceptionCode K I) :=
  AtPair D (FinTest e.val.2.2) (x e.val.1) (x e.val.2.1)

theorem avoid_all (h : ∀ e : ExceptionCode K I, ¬ Exceptional D x e) : AllFree K D x := by
  intro i j ne P _ p hit n pos
  obtain ⟨q,g⟩ := all_tests p
  have test (X : Type) (D : StructureOn L X) (a b) :
      AtPair D p a b ↔ AtPair D (FinTest q) a b := by
    have emp : (Empty.elim : Empty → Finset X) = fun _ => ∅ := funext fun u => u.elim
    simpa only [AtPair,Interp,emp] using g X D (AtTwo a b)
  by_contra fail
  have small : SmallCode K q := by
    refine ⟨n,pos,?_⟩
    rintro Y E mem ⟨u,v,hu,hv,t⟩
    exact fail ⟨Y,E,mem,u,v,hu,hv,fun k l => (test _ _ _ _).mpr (t k l)⟩
  exact h ⟨(i,j,q),ne,small⟩ ((test _ _ _ _).mp hit)

theorem visible_all [Fintype I] {U B Y : Type} {o : Observation L T U B I}
    {E : StructureOn L Y} {y : I → Y} (a : InBase (Public o D) x) (b : InBase (Public o E) y)
    (h : ∀ q : Numbered T (Fintype.card I),
      Expressed (ExpansionOf o D) (FinTest q) x ↔ Expressed (ExpansionOf o E) (FinTest q) y) :
    Matches o D x E y := by
  intro p
  obtain ⟨q,g⟩ := all_tests p
  have eq (W : Type) (F : StructureOn L W) (w : I → W) (hw : InBase (Public o F) w) :
      Expressed (ExpansionOf o F) p w ↔ Expressed (ExpansionOf o F) (FinTest q) w := by
    let A := ExpansionOf o F
    let v : I → ↥(VisiblePart A Set.univ) := fun i => ⟨_,trivial,hw i⟩
    have t := g _ (Reduct A Set.univ) v
    have emp {Z : Type} : (Empty.elim : Empty → Finset Z) = fun _ => ∅ := funext fun u => u.elim
    refine (visible_truth A p v).trans (Iff.trans ?_ (visible_truth A (FinTest q) v).symm)
    simpa only [Interp,emp] using t
  exact (eq _ _ x a).trans ((h q).trans (eq _ _ y b).symm)

end SparseFO
