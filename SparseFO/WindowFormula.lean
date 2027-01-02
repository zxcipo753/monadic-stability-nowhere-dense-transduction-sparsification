module
public import SparseFO.RadixBlocks

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} {I A : Type} [Fintype I] [Fintype A] [Encodable I] [Encodable A]
    {m : ℕ} (live : I → Bare L A) (same : I → I → Bare L (A ⊕ A))
    (test : I → RealFO L A A)

def windowBody (i : I) : RealFO L (WindowLabels I A) A :=
  .conj (.neg (boundary false i)) (.conj (boundary true i)
    (.conj (liftBare (live i)) (.conj (.subst Sum.inr id (test i))
      (.neg (someRow fun j => .conj (.subst id Sum.inl (boundary false j))
        (liftBare (same j i)))))))

def windowQuestion : RealFO L (WindowLabels I A) Empty :=
  someRow fun i => .subst id Sum.inl (windowBody live same test i)

variable (D : StructureOn L (Fin m)) (x : Fin m) (l u : ℕ) (p : A → Finset (Fin m))
    (T : RowTests (Fintype.card I * m^Fintype.card A))
    (q : Fin (Fintype.card I * m^Fintype.card A) → Bool)
    (a : ∀ i, T.live i = true ↔ Interp D (live (radixOrder I A m i).1) (radixOrder I A m i).2)
    (b : ∀ i j, T.same i j = true ↔ Interp D (same (radixOrder I A m i).1
      (radixOrder I A m j).1) (Sum.elim (radixOrder I A m i).2 (radixOrder I A m j).2))
    (c : ∀ i, q i = true ↔ RealSat D (test (radixOrder I A m i).1) p (radixOrder I A m i).2)

include x a b c

theorem window_body (i : Fin (Fintype.card I * m^Fintype.card A)) :
    RealSat D (windowBody live same test (radixOrder I A m i).1)
      (windowMarks l u p) (radixOrder I A m i).2 ↔
    l ≤ i.val ∧ i.val < u ∧ T.live i = true ∧ q i = true ∧
      ¬ ∃ j : Fin (Fintype.card I * m^Fintype.card A), j.val < l ∧ T.same j i = true := by
  let v := (radixOrder I A m i).2
  let M : WindowLabels I A → Finset (Fin m) := windowMarks l u p
  change ((¬ RealSat D (boundary false (radixOrder I A m i).1) M v) ∧
    RealSat D (boundary true (radixOrder I A m i).1) M v ∧
    RealSat D (liftBare (live (radixOrder I A m i).1)) M v ∧
    RealSat D (test (radixOrder I A m i).1) p v ∧ ¬ RealSat D (someRow _) M v) ↔ _
  unfold M v
  rw [boundary_at D x,boundary_at D x,lift_bare,← a,← c,some_row]
  simp only [RealSat,Function.comp_id,Sum.elim_comp_inl,not_lt,Bool.false_eq_true,
    ↓reduceIte,boundary_at D x,lift_bare,← b]

theorem window_question :
    RealSat D (windowQuestion live same test) (windowMarks l u p) Empty.elim ↔
      rowWindow T q l u = true := by
  rw [windowQuestion,some_row]
  simp only [rowWindow,List.any_eq_true,List.all_eq_true,List.mem_finRange,true_and,
    Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.and_eq_false_imp,forall_const]
  apply exists_congr
  intro i
  apply (window_body live same test D x l u p T q a b c i).trans
  simp [and_assoc]

end SparseFO
