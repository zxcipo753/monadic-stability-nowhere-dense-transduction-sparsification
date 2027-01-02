module
public import SparseFO.CompareRows

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X P : Type} {E O : X → X → Prop} {w h : ℕ}
  {c : X → Fin (w+1)} {M : P → Finset X}

def OrderTags (P : Type) (w : ℕ) : Bare (CoreLang P w) TwoRoles :=
  let x := Sum.inl ()
  let y := Sum.inr ()
  SomeQuery fun b : Fin (w+1) × Fin (w+1) =>
    .conj (CMark (.inr b.1) x) (.conj (CMark (.inr b.2) y)
      (if b.1 < b.2 then .eq x x else if b.1 = b.2 then CAtom true x y else .neg (.eq x x)))

variable [Finite X]

theorem order_tags (x y : X) :
    AtPair (CoreData E O h c M) (OrderTags P w) x y ↔ ColoredLine O c x y := by
  let D := CoreData E O h c M
  let v := AtTwo x y
  let a : TwoRoles := Sum.inl ()
  let b : TwoRoles := Sum.inr ()
  have color (j) (i : TwoRoles) : Interp D (CMark (.inr j) i) v ↔ c (v i) = j :=
    Set.Finite.mem_toFinset _
  unfold AtPair OrderTags
  rw [show (fun _ : Empty => (∅ : Finset X)) = Empty.elim from funext fun i => i.elim]
  have z (i j : Fin (w+1)) :
      Interp D (if i < j then .eq a a else if i = j then CAtom true a b else .neg (.eq a a)) v ↔
        i < j ∨ i = j ∧ O x y := by
    split
    · rename_i l; exact iff_of_true rfl (.inl l)
    rename_i l
    split
    · rename_i e; exact (or_iff_right l).trans (and_iff_right e) |>.symm
    rename_i e
    exact iff_of_false (fun g => g rfl) (fun p => e (p.resolve_left l).1)
  apply (some_query _ _ _).trans
  constructor
  · rintro ⟨⟨i,j⟩,m,n,g⟩
    have ex : c x = i := (color _ (.inl ())).mp m
    have ey : c y = j := (color _ (.inr ())).mp n
    unfold ColoredLine; rw [ex,ey]
    exact (z i j).mp g
  exact fun e => ⟨(c x,c y),(color _ (.inl ())).mpr rfl,(color _ (.inr ())).mpr rfl,
    (z _ _).mpr e⟩

omit [Finite X] in
theorem uniform_compare (S : Finset (RowQuery (CoreLang P w))) (h : ℕ) :
    ∃ p : Bare (CoreLang P w) TwoRoles,
      ∀ (X : Type) [Finite X] (E O : X → X → Prop) (M : P → Finset X) (c : X → Fin (w+1)),
      ForestOrder O → ChainColors O h c →
      RowLine (CoreData E O h c M) p {x | CoreAt O h x} S := by
  obtain ⟨p,g⟩ := compare_rows (TrimRows P w).distinguished (OrderTags P w) S
  refine ⟨p,?_⟩
  intro X _ E O M c o t
  let D := CoreData E O h c M
  have e : InDomain D (TrimRows P w).distinguished = {x | CoreAt O h x} :=
    Set.ext (is_core E O h c M)
  have v := g X D
  rw [e] at v
  apply v
  have u : (fun x y : {x | CoreAt O h x} => AtPair D (OrderTags P w) x.val y.val) =
      (fun x y => ColoredLine O c x.val y.val) :=
    funext fun _ => funext fun _ => propext (order_tags _ _)
  rw [u]
  exact core_line o t

omit [Finite X] in
theorem empty_keys {L : ℕ → Type} (D : StructureOn L X) (S : Finset (RowQuery L))
    (U : Set X) (e : ∀ x, x ∉ U) :
    ∃ key : X → (↥S → Prop), ∀ x y, key x = key y → Matching D U S x y := by
  let key := fun x (q : ↥S) => ∃ v, InBase U v ∧ AnswersAt D q.val v x
  refine ⟨key,?_⟩
  intro x y g q m v hv
  have eq (z) : key z ⟨q,m⟩ ↔ AnswersAt D q v z := by
    constructor
    · rintro ⟨u,_,t⟩
      rwa [show u = v from funext fun i => (e _ (hv i)).elim] at t
    exact fun t => ⟨v,hv,t⟩
  exact (eq x).symm.trans ((Iff.of_eq (congrFun g ⟨q,m⟩)).trans (eq y))

end
end SparseFO
