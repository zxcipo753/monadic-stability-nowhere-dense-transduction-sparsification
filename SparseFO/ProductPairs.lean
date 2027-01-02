module
public import SparseFO.ProductBook

@[expose] public section
open Function
namespace SparseFO
variable {L : ℕ → Type} {X : Type} {D : StructureOn L X} {w n : ℕ}
abbrev TripleSlot := TwoRoles ⊕ Unit
abbrev TLeft : TripleSlot := .inl (.inl ())
abbrev TRight : TripleSlot := .inl (.inr ())
abbrev TOut : TripleSlot := .inr ()

def TripleTags (i : Fin w) : TripleSlot → Slots w :=
  Sum.elim (AtTwo i.castSucc 0) (Point i.succ)

def AppendTable (L : ℕ → Type) (i : Fin w) : RawTable L (Slots w) (Slots w) TripleSlot :=
  fun t => .conj (.allOf fun j => QConst (t j = TripleTags i j))
    (.allOf fun j => .eq (TOut,j) (if j = i.succ then (TRight,0) else (TLeft,j)))

def AppendExpr (L : ℕ → Type) (i : Fin w) := QLift (ProductBook L w) (AppendTable L i)

def Appended (i : Fin w) (v : TripleSlot → ProductNode w D) :=
  (∀ j, (v j).1 = TripleTags i j) ∧
  ∀ j, Contents (v TOut) j = if j = i.succ then Contents (v TRight) 0 else Contents (v TLeft) j

theorem append_expr (i : Fin w) (v : TripleSlot → ProductNode w D) :
    (AppendExpr L i).run D v ↔ Appended i v := by
  rw [AppendExpr,product_eval]
  apply and_congr (forall_congr' fun _ => q_const _ _ _)
  apply forall_congr'
  intro j
  change Contents (v TOut) j = (fun z : TripleSlot × Slots w => Contents (v z.1) z.2)
    (if j = i.succ then (TRight,0) else (TLeft,j)) ↔ _
  split <;> rfl

theorem append_parent (i : Fin w) {v : TripleSlot → ProductNode w D} (h : Appended i v)
    (j : Slots w) :
    Contents (v TLeft) j = Contents (v TOut) (if j = i.succ then 0 else j) := by
  have z : (0 : Slots w) ≠ i.succ := Fin.succ_ne_zero i |>.symm
  by_cases e : j = i.succ
  · subst j
    rw [ite_eq_left rfl,contents_live (v TLeft) i.succ (by
      rw [h.1]; exact Nat.lt_succ_self _),h.2,ite_eq_right z]
  rw [ite_eq_right e,h.2,ite_eq_right e]

theorem append_child (i : Fin w) (D : StructureOn L X) :
    DeterminesAt (AppendExpr L i) Sum.inl TOut D := by
  intro a b u v e
  have x := (append_expr i _).mp u
  have y := (append_expr i _).mp v
  apply product_ext ((x.1 TOut).trans (y.1 TOut).symm)
  funext j
  rw [x.2,y.2,show a TRight = b TRight from e _,show a TLeft = b TLeft from e _]

theorem append_parents (i : Fin w) (D : StructureOn L X) (j : TwoRoles) :
    DeterminesAt (AppendExpr L i) Sum.inr (.inl j) D := by
  intro a b u v e
  have x := (append_expr i _).mp u
  have y := (append_expr i _).mp v
  have z : a TOut = b TOut := e ()
  apply product_ext ((x.1 _).trans (y.1 _).symm)
  rcases j with ⟨⟩|⟨⟩
  · funext k
    exact (append_parent i x k).trans (by rw [z,← append_parent i y])
  have same : Contents (a TRight) 0 = Contents (b TRight) 0 := by
    have g := x.2 i.succ
    have k := y.2 i.succ
    simp only [z] at g k
    exact g.symm.trans k
  obtain ⟨s,es⟩ := (real_range (ProductBook L w) (a TRight)).mp (x.1 TRight)
  obtain ⟨t,et⟩ := (real_range (ProductBook L w) (b TRight)).mp (y.1 TRight)
  change Contents (a TRight) = Contents (b TRight)
  rw [← es,← et,real_contents,real_contents] at same ⊢
  exact funext fun _ => same

theorem append_surjective (i : Fin w) (D : StructureOn L X) :
    Supplied (AppendExpr L i) i.succ (AtTwo i.castSucc 0) D := by
  intro x tag
  let a := fun j => Contents x (if j = i.succ then 0 else j)
  have live : LiveCode (ProductBook L w) D i.castSucc a := by
    apply (product_live _ _ _).mpr
    intro j g
    simp only [a,ite_eq_right (Ne.symm (Fin.succ_ne_zero i))]
    split
    · rfl
    next ne =>
      exact contents_live x j (by
        rw [tag]
        exact lt_of_le_of_ne (show i.val + 1 ≤ j.val from g) (Ne.symm ne))
  let l := QMk (ProductBook L w) D i.castSucc a live
  let r := QReal (ProductBook L w) D (Contents x i.succ)
  refine ⟨AtTwo l r,fun j => by cases j <;> rfl,?_⟩
  apply (append_expr i _).mpr
  refine ⟨?_,?_⟩
  · rintro ((_ | _) | _)
    · rfl
    · rfl
    exact tag
  intro j
  change Contents x j = if j = i.succ then Contents r 0 else Contents l j
  have h : Contents l = a := product_contents (i := i.castSucc) ⟨live,rfl⟩
  rw [h,show Contents r = _ from real_contents w D (Contents x i.succ)]
  by_cases e : j = i.succ <;> simp [a,e]

theorem append_exclusion (i : Fin w) (few : ∀ f : Fin (n+1) → X, ¬ Injective f) :
    ¬ RectangleOf (QBinary (QPairDomain (AppendExpr L i)) D) (n+1) := by
  rintro ⟨a,b,_,inj,e⟩
  have real (j) : ∃ x, QReal (ProductBook L w) D x = b j := by
    obtain ⟨z,h⟩ := (q_pair_domain _ _ _ _).mp (e 0 j)
    exact (real_range _ _).mp (((append_expr i _).mp h).1 TRight)
  choose f hf using real
  exact few f (fun j k g => inj (by rw [← hf j,← hf k,g]))

end SparseFO
