module
public import SparseFO.TupleAnswers

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} {X : Type} {D : StructureOn L X} {t : Bare L Unit} {o : Bare L TwoRoles}

def CompareOne (t : Bare L Unit) (o : Bare L TwoRoles) (q : RowQuery L) : Bare L TwoRoles :=
  let a : Fin q.1 → Fin q.1 ⊕ TwoRoles := Sum.inl
  let x := Sum.inr (.inl ())
  let y := Sum.inr (.inr ())
  ExistsIn t (.conj (.conj (.neg (TestAt q a x)) (TestAt q a y)) (EarlierMatch o t q a x y))

theorem compare_one (q : RowQuery L) (x y : X) :
    AtPair D (CompareOne t o q) x y ↔
    FirstDifference (ParamOrder D t o) BitBefore (AnswerKey D t q x) (AnswerKey D t q y) := by
  unfold AtPair CompareOne
  rw [show (fun _ : Empty => (∅ : Finset X)) = Empty.elim from funext fun i => i.elim]
  simp only
  change Interp D (ExistsIn t _) _ ↔ _
  rw [exists_in]
  apply exists_congr
  intro b
  let v := Sum.elim (Subtype.val ∘ b) (AtTwo x y)
  let a : Fin q.1 → Fin q.1 ⊕ TwoRoles := Sum.inl
  exact and_congr (and_congr (not_congr (test_at D q a (.inr (.inl ())) v))
    (test_at D q a (.inr (.inr ())) v)) (earlier_match D o t q a _ _ v b rfl)

def ThenTest (p r : Bare L TwoRoles) : Bare L TwoRoles :=
  PlusBit p (.conj (.conj (.neg p) (.neg (EdgeInstance p (.inr ()) (.inl ())))) r)

theorem then_test (p r : Bare L TwoRoles) (x y : X) :
    AtPair D (ThenTest p r) x y ↔ AtPair D p x y ∨
      (¬ AtPair D p x y ∧ ¬ AtPair D p y x) ∧ AtPair D r x y := by
  rw [ThenTest,AtPair,plus_bit]
  have e := edge_instance D p (.inr ()) (.inl ()) (AtTwo x y)
  unfold Interp at e
  rw [show (Empty.elim : Empty → Finset X) = fun _ => ∅ from funext fun i => i.elim] at e
  exact or_congr Iff.rfl (and_congr (and_congr Iff.rfl (not_congr e)) Iff.rfl)

theorem compare_rows (t : Bare L Unit) (o : Bare L TwoRoles) (S : Finset (RowQuery L)) :
    ∃ p : Bare L TwoRoles, ∀ (X : Type) [Finite X] (D : StructureOn L X),
      StrictLine (fun x y : ↥(InDomain D t) => AtPair D o x.val y.val) →
      RowLine D p (InDomain D t) S := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨.neg (.eq (.inl ()) (.inl ())),?_⟩
    intro X _ D _
    exact ⟨Unit,fun _ _ => False,fun _ => (),⟨fun _ => id,fun _ _ _ => False.elim,
      fun x y n => (n (Subsingleton.elim _ _)).elim⟩,fun _ _ => iff_of_false (fun e => e rfl) id,
        fun _ _ _ _ m => (notMem_empty _ m).elim⟩
  | @insert q S _ ih =>
    obtain ⟨p,g⟩ := ih
    refine ⟨ThenTest (CompareOne t o q) p,?_⟩
    intro X _ D h
    obtain ⟨Y,R,f,l,a,m⟩ := g X D h
    let A := Fin q.1 → ↥(InDomain D t)
    let B := FirstDifference (ParamOrder (n := q.1) D t o) BitBefore
    have b : StrictLine B := difference_line (difference_line strict_lt_line h) bit_line
    refine ⟨(A → Prop) × Y,Prioritize B R,fun x => (AnswerKey D t q x,f x),
      prioritize_line b l,?_,?_⟩
    · intro x y
      rw [then_test,compare_one,compare_one,a,line_tie b]
      rfl
    intro x y e r z
    obtain ⟨u,v⟩ := Prod.mk.inj e
    rcases mem_insert.mp z with rfl|w
    · intro j nj
      let val := fun i => (⟨j i,nj i⟩ : ↥(InDomain D t))
      exact Iff.of_eq (congrFun u val)
    exact m x y v r w

end
end SparseFO
