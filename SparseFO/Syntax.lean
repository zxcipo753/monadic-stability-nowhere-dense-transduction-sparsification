module
public import SparseFO.Cut

public section
namespace SparseFO

variable {k p n : ℕ} {C I : Type}

def AllClosed : {n : ℕ} → FO k 1 p n → FO k 1 p 0
  | 0, f => f
  | _+1, f => AllClosed (.neg (.ex (.neg f)))

theorem all_closed {X : Type} (R : Rel k X) (M : Marks 1 p X) (f : FO k 1 p n) :
    Holds R M (AllClosed f) Fin.elim0 ↔ ∀ a, Holds R M f a := by
  induction n with
  | zero =>
    rw [AllClosed]
    exact ⟨fun h a => by rw [Subsingleton.elim a (Fin.elim0 : Fin 0 → Fin 1 × X)]; exact h,
      fun h => h _⟩
  | succ n ih =>
    rw [AllClosed,ih]
    simp only [Holds,not_exists,not_not]
    constructor
    · intro h a
      have eq : Fin.cons (a 0) (fun i : Fin n => a i.succ) = a := by
        funext i
        cases i using Fin.cases <;> rfl
      rw [← eq]
      exact h _ _
    · exact fun h _ _ => h _

theorem conjunction [Fintype I] (f : I → FO k 1 p n) :
    ∃ g : FO k 1 p n, ∀ (X : Type) (R : Rel k X) M a,
      Holds R M g a ↔ ∀ i, Holds R M (f i) a := by
  classical
  suffices h : ∀ s : Finset I, ∃ g : FO k 1 p n, ∀ (X : Type) (R : Rel k X) M a,
      Holds R M g a ↔ ∀ i ∈ s, Holds R M (f i) a by simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨.neg (.ex (.neg (.eq 0 0))),fun _ _ _ _ => by simp [Holds]⟩
  | @insert i s _ ih =>
    obtain ⟨g,h⟩ := ih
    exact ⟨.conj (f i) g,fun X R M a => by simp [Holds,h]⟩

def NoMarks (X : Type) : Marks 1 0 X := fun _ => Fin.elim0

theorem comparison_sentence (k : ℕ) :
    ∃ f : FO k 1 0 0, ∀ (X : Type) (R : Rel k X),
      Holds R (NoMarks X) f Fin.elim0 ↔ ComparableDiag R := by
  classical
  obtain ⟨d,hd⟩ := conjunction (fun z : Fin k × Fin k => (FO.origin z.1 z.2 : FO k 1 0 k))
  let r : FO k 1 0 k := .atom id
  have eq (X : Type) (R : Rel k X) (a : Fin k → Fin 1 × X) :
      Holds R (NoMarks X) d a ↔ Diag (fun i => (a i).2) := by
    rw [hd]
    exact ⟨fun h i j => h (i,j),fun h z => h z.1 z.2⟩
  let left := AllClosed (.neg (.conj r (.neg d)))
  let right := AllClosed (.neg (.conj d (.neg r)))
  refine ⟨.neg (.conj (.neg left) (.neg right)),fun X R => ?_⟩
  have l : Holds R (NoMarks X) left Fin.elim0 ↔ ∀ t, R t → Diag t := by
    simp only [left,all_closed,Holds,eq,r,not_and,not_not]
    exact ⟨fun h t => h (fun i => (0,t i)),fun h a => h (fun i => (a i).2)⟩
  have g : Holds R (NoMarks X) right Fin.elim0 ↔ ∀ t, Diag t → R t := by
    simp only [right,all_closed,Holds,eq,r,not_and,not_not]
    exact ⟨fun h t => h (fun i => (0,t i)),fun h a => h (fun i => (a i).2)⟩
  rw [Holds,Holds,Holds,Holds,l,g]
  rw [← not_or,not_not]
  rfl

abbrev Query (C : Type) (k : ℕ) := ∀ X : Type, (X → C) → Rel k X
abbrev Palette (C : Type) [Fintype C] [DecidableEq C] := Fintype.card (C → Bool)

noncomputable def ColorMarks [Fintype C] [DecidableEq C] {X : Type} (u : X → C) : Marks 1 (Palette C) X :=
  fun x i => (Fintype.equivFin (C → Bool)).symm i (u x.2)

/-- An edgeless host with unary colors, one copy, and the entire domain selected. -/
def Express [Fintype C] [DecidableEq C] (P : Query C k) : Prop :=
  ∃ f : FO 2 1 (Palette C) k, ∀ (X : Type) (u : X → C) t,
    Holds (fun _ => False) (ColorMarks u) f (fun i => (0,t i)) ↔ P X u t

variable [Fintype C] [DecidableEq C] {P Q : Query C k}

theorem exp_bit (i : Fin k) (b : C → Bool) :
    Express (fun _ u t => b (u (t i)) = true) := by
  refine ⟨.mark i (Fintype.equivFin _ b),fun X u t => ?_⟩
  simp [Holds,ColorMarks]

theorem exp_neg (a : Express P) : Express (fun X u t => ¬ P X u t) := by
  obtain ⟨f,h⟩ := a
  exact ⟨.neg f,fun X u t => not_congr (h X u t)⟩

theorem exp_and (a : Express P) (b : Express Q) :
    Express (fun X u t => P X u t ∧ Q X u t) := by
  obtain ⟨f,h⟩ := a
  obtain ⟨g,e⟩ := b
  exact ⟨.conj f g,fun X u t => and_congr (h X u t) (e X u t)⟩

theorem exp_or (a : Express P) (b : Express Q) :
    Express (fun X u t => P X u t ∨ Q X u t) := by
  simpa only [← not_or,not_not] using exp_neg (exp_and (exp_neg a) (exp_neg b))

theorem exp_iff (a : Express P) (b : Express Q) :
    Express (fun X u t => P X u t ↔ Q X u t) := by
  simpa only [iff_iff_implies_and_implies,not_and,not_not] using exp_and (exp_neg (exp_and a (exp_neg b))) (exp_neg (exp_and b (exp_neg a)))

theorem exp_all [Fintype I] {F : I → Query C k} (h : ∀ i, Express (F i)) :
    Express (fun X u t => ∀ i, F i X u t) := by
  unfold Express at h
  choose f hf using h
  obtain ⟨g,hg⟩ := conjunction f
  exact ⟨g,fun X u t => (hg _ _ _ _).trans (forall_congr' fun i => hf i X u t)⟩

theorem exp_some [Fintype I] {F : I → Query C k} (h : ∀ i, Express (F i)) :
    Express (fun X u t => ∃ i, F i X u t) := by
  classical
  simpa only [not_forall,not_not] using exp_neg (exp_all (F := fun i X u t => ¬ F i X u t)
    (fun i => exp_neg (h i)))

theorem roles_formula (k : ℕ) :
    Express (C := Fin k → Bool) (k := k) (fun _ u t => ∀ i, u (t i) i = true) :=
  exp_all (C := Fin k → Bool) (k := k) (F := fun i _ u t => u (t i) i = true) fun i =>
    exp_bit i (fun z : Fin k → Bool => z i)

open scoped Classical in
theorem paint_formula (k : ℕ) :
    Express (C := Dye k) (k := k) (fun _ u t => PaintDecode u t) := by
  classical
  have diag : Express (C := Dye k) (k := k) (fun _ _ t => Diag t) := by
    unfold Diag
    apply exp_all
    intro i
    apply exp_all
    intro j
    exact ⟨.origin i j,fun _ _ _ => Iff.rfl⟩
  have flag : Express (C := Dye k) (k := k) (fun _ u t => ∀ i, (u (t i)).1 = true) := by
    apply exp_all
    exact fun i => exp_bit i Prod.fst
  have variant : Express (C := Dye k) (k := k) (fun _ u t => ∀ i, (u (t i)).2.1 = true) := by
    apply exp_all
    exact fun i => exp_bit i (fun z : Dye k => z.2.1)
  unfold PaintDecode
  refine exp_or (exp_and (exp_or (exp_and diag (exp_neg flag)) (exp_and (exp_iff diag flag) ?_))
    (exp_neg (exp_and variant ?_))) (exp_and variant ?_)
  · apply exp_some
    intro i
    apply exp_and
    · apply exp_all
      intro j
      by_cases h : j < i
      · simp only [h,true_implies]
        exact exp_bit j (fun z : Dye k => (z.2.2 j).1)
      · simp only [h,false_implies]
        exact ⟨.eq j j,fun _ _ _ => iff_of_true rfl trivial⟩
    · exact exp_bit i (fun z : Dye k => (z.2.2 i).2.1)
  · apply exp_all
    exact fun i => exp_bit i (fun z : Dye k => (z.2.2 i).2.2.1)
  · apply exp_all
    exact fun i => exp_bit i (fun z : Dye k => (z.2.2 i).2.2.2)

end SparseFO
