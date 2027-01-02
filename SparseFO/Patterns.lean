module
public import SparseFO.Partite
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section
namespace SparseFO

variable {A B D : Pattern} {n m : ℕ} {Y : Type}

abbrev BipCopy (A B : Pattern) := {p : Place A B.l B.r //
  Asc p ∧ ∀ i j, B.bit (p.1 i) (p.2 j) = A.bit i j}

def Follow (q : BipCopy B D) (p : BipCopy A B) : BipCopy A D :=
  ⟨(q.val.1 ∘ p.val.1,q.val.2 ∘ p.val.2),
    ⟨q.property.1.1.comp p.property.1.1,q.property.1.2.comp p.property.1.2⟩,
    fun i j => (q.property.2 _ _).trans (p.property.2 i j)⟩

def Subplace (u : Place B n m) (p : BipCopy A B) : Place A n m :=
  (u.1 ∘ p.val.1,u.2 ∘ p.val.2)

def RestrictLabels (x : Labels B Y) (p : BipCopy A B) : Labels A Y :=
  (x.1 ∘ p.val.1,x.2 ∘ p.val.2)

theorem asc_subplace {u : Place B n m} (a : Asc u) (p : BipCopy A B) :
    Asc (Subplace u p) :=
  ⟨a.1.comp p.property.1.1,a.2.comp p.property.1.2⟩

theorem realizes_subplace {u : Place B n m} {Q : MatrixBit n m Y} {x : Labels B Y}
    (h : Realizes Q u x) (p : BipCopy A B) :
    Realizes Q (Subplace u p) (RestrictLabels x p) :=
  fun i j => (h _ _).trans (p.property.2 i j)

noncomputable def StartBits (B : Pattern) (n m : ℕ) : MatrixBit n m (Place B n m) :=
  fun i j p _ => Prescribed p i j

def FixedLabels (u : Place B n m) : Labels B (Place B n m) := (fun _ => u,fun _ => u)

theorem homogeneous_slots (A B : Pattern) (C : Type) [Finite C] [Nonempty C] :
    ∃ (n m : ℕ) (Y : Type) (_ : Finite Y) (Q : MatrixBit n m Y),
      ∀ c : Place A n m → Labels A Y → C,
      ∃ (u : Place B n m) (x : Labels B Y), Asc u ∧ Realizes Q u x ∧
        ∃ k, ∀ p : BipCopy A B, c (Subplace u p) (RestrictLabels x p) = k := by
  classical
  obtain ⟨n,m,ram⟩ := slot_product C A.l A.r B.l B.r
  let P := StartBits B n m
  obtain ⟨Y,fi,Q,h⟩ := many_placements P (Finset.univ : Finset (Place A n m)).toList C
  refine ⟨n,m,Y,fi,Q,fun c => ?_⟩
  obtain ⟨f,hf,mono⟩ := h c
  have colors (p : Place A n m) :
      ∃ k, Asc p → ∀ z, Realizes P p z → c p (Relabel f p z) = k := by
    by_cases a : Asc p
    · obtain ⟨k,hk⟩ := mono p (by simp) a
      exact ⟨k,fun _ => hk⟩
    · exact ⟨Classical.arbitrary C,fun e => (a e).elim⟩
  choose color hc using colors
  obtain ⟨l,r,ml,mr,k,hk⟩ := ram (fun l r => color (l,r))
  let u : Place B n m := (l,r)
  have a : Asc u := ⟨ml,mr⟩
  have init : Realizes P u (FixedLabels u) := prescribed_bit a
  refine ⟨u,Relabel f u (FixedLabels u),a,realizes_map hf init,k,fun p => ?_⟩
  exact (hc (Subplace u p) (asc_subplace a p) _ (realizes_subplace init p)).trans
    (hk _ _ p.property.1.1 p.property.1.2)

section
variable [Fintype Y] [LinearOrder Y]

noncomputable def SlotNumber (Y : Type) [Fintype Y] [LinearOrder Y] (n : ℕ) :
    (Fin n ×ₗ Y) ≃o Fin (Fintype.card (Fin n ×ₗ Y)) :=
  (Fintype.orderIsoFinOfCardEq (Fin n ×ₗ Y) rfl).symm

noncomputable def Unslot (Q : MatrixBit n m Y) : Pattern :=
  ⟨Fintype.card (Fin n ×ₗ Y), Fintype.card (Fin m ×ₗ Y), fun i j =>
    let a := ofLex ((SlotNumber Y n).symm i)
    let b := ofLex ((SlotNumber Y m).symm j)
    Q a.1 b.1 a.2 b.2⟩

noncomputable def Flatten (Q : MatrixBit n m Y) (u : Place A n m) (x : Labels A Y)
    (a : Asc u) (h : Realizes Q u x) : BipCopy A (Unslot Q) := by
  refine ⟨(fun i => SlotNumber Y n (toLex (u.1 i,x.1 i)),
    fun j => SlotNumber Y m (toLex (u.2 j,x.2 j))),⟨?_,?_⟩,?_⟩
  · exact fun _ _ e => (SlotNumber Y n).strictMono (Prod.Lex.left _ _ (a.1 e))
  · exact fun _ _ e => (SlotNumber Y m).strictMono (Prod.Lex.left _ _ (a.2 e))
  · intro i j
    simp only [Unslot]
    rw [(SlotNumber Y n).symm_apply_apply, (SlotNumber Y m).symm_apply_apply]
    exact h i j

end

theorem ordered_patterns (A B : Pattern) (C : Type) [Finite C] :
    ∃ D : Pattern, ∀ c : BipCopy A D → C, ∃ u : BipCopy B D,
      ∀ p q : BipCopy A B, c (Follow u p) = c (Follow u q) := by
  classical
  let := Fintype.ofFinite C
  obtain ⟨n,m,Y,fi,Q,h⟩ := homogeneous_slots A B (Option C)
  let := Fintype.ofFinite Y
  let := LinearOrder.lift' _ (Fintype.equivFin Y).injective
  refine ⟨Unslot Q,fun c => ?_⟩
  let color (p : Place A n m) (x : Labels A Y) : Option C :=
    if e : Asc p ∧ Realizes Q p x then some (c (Flatten Q p x e.1 e.2)) else none
  obtain ⟨u,x,a,r,k,mk⟩ := h color
  refine ⟨Flatten Q u x a r,fun p q => ?_⟩
  have hz (b : BipCopy A B) : some (c (Follow (Flatten Q u x a r) b)) = k := by
    have e := mk b
    unfold color at e
    rw [dite_eq_left (And.intro (asc_subplace a b) (realizes_subplace r b))] at e
    exact e
  exact Option.some.inj ((hz p).trans (hz q).symm)

theorem simultaneous_patterns (B : Pattern) (t : ℕ) (A : Fin t → Pattern)
    (C : Fin t → Type) [∀ i, Finite (C i)] :
    ∃ D : Pattern, ∀ c : ∀ i, BipCopy (A i) D → C i, ∃ u : BipCopy B D,
      ∀ i (p q : BipCopy (A i) B), c i (Follow u p) = c i (Follow u q) := by
  induction t generalizing B with
  | zero =>
    exact ⟨B,fun _ => ⟨⟨(id,id),⟨strictMono_id,strictMono_id⟩,fun _ _ => rfl⟩,
      fun i => i.elim0⟩⟩
  | succ t ih =>
    obtain ⟨E,h⟩ := ih B (fun i => A i.succ) (fun i => C i.succ)
    obtain ⟨D,d⟩ := ordered_patterns (A 0) E (C 0)
    refine ⟨D,fun c => ?_⟩
    obtain ⟨v,hv⟩ := d (c 0)
    obtain ⟨u,hu⟩ := h (fun i p => c i.succ (Follow v p))
    refine ⟨Follow v u,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact fun p q => hv (Follow u p) (Follow u q)
    | succ i => exact hu i

end SparseFO
