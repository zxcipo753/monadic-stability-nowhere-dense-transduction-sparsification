module
public import SparseFO.QuietPartitions

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X C B : Type} {p : X → ℕ} {π : X → X} {F : X → X → C} {n t k d : ℕ}
  {O : X → X → Prop} {E : B → X → X → Prop}

def ColorCarries (F : X → X → C) (E : B → X → X → Prop) :=
  ∀ x y z w, F x y = F z w → ∀ b, E b x y ↔ E b z w

theorem red_from_live (g : ∀ a, ∃ s : Finset X, s.card ≤ d ∧
    ∀ x y z w, π x = a → π z = a → π y = π w → π y ∉ s →
      ∀ b, (E b x y ↔ E b z w) ∧ (E b y x ↔ E b w z)) : Nonempty (RedMap E d π) := by
  choose s h using g
  refine ⟨⟨fun a => insert a (s a),fun _ => mem_insert_self _ _,
    fun a => (card_insert_le _ _).trans (Nat.succ_le_succ (h a).1),?_⟩⟩
  intro a b e
  have ne : b ∉ s a := fun t => e (mem_insert_of_mem t)
  constructor
  · intro j x y z w u v r l
    exact ((h a).2 x y z w u r (v.trans l.symm) (by rw [v]; exact ne) j).1
  intro j y x w z v u l r
  exact ((h a).2 x y z w u r (v.trans l.symm) (by rw [v]; exact ne) j).2

theorem quiet_red (r : Reversible F) (b : ColorCarries F E) (g : LightDivision F k t n p)
    (h : Inside π (SameRow F k p)) (c : FewLabels p π (RowLimit k t + RowLimit k t)) :
    Nonempty (RedMap E (WidthLimit k t) π) := by
  apply red_from_live
  intro a
  by_cases m : a ∈ Set.range π
  · obtain ⟨u,rfl⟩ := m
    obtain ⟨s,l,q⟩ := row_neighbors g c _ (g.1 u)
    refine ⟨s,l,?_⟩
    intro x y z w i j e o f
    have v := quiet_square r h (i.trans j.symm) e (by rw [(h _ _ i).1]; exact q y o)
    exact ⟨b _ _ _ _ v f,b _ _ _ _ (r _ _ _ _ v) f⟩
  exact ⟨∅,by simp,fun x _ _ _ e => (m ⟨x,e⟩).elim⟩

theorem small_finish [Fintype X] (c : ∃ s : Finset X, s.card ≤ d ∧ ∀ x, π x ∈ s) :
    Contracts E d π := by
  have h : FewLabels (fun _ => 0) π d := by
    obtain ⟨s,m,g⟩ := c
    exact fun _ => ⟨s,m,fun x _ => g x⟩
  refine interpolate_parts (R := fun _ _ => True)
    ⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩ (fun _ _ _ => trivial) ?_
    (fun _ _ t => .last (fun x y => t x y trivial))
  intro ρ e _
  obtain ⟨s,m,g⟩ := labels_shrink h e 0
  exact red_from_live fun _ => ⟨s,m,fun _ y _ _ _ _ _ f => (f (g y rfl)).elim⟩

theorem division_contracts [Fintype X] (r : Reversible F) (b : ColorCarries F E)
    (l : 2 ≤ k) (u : 0 < t) (f : ¬ RichGrid O F k t) (o : RunsInOrder p O)
    (g : LightDivision F k t n p) (h : Inside π (SameRow F k p))
    (c : FewLabels p π (RowLimit k t)) : Contracts E (WidthLimit k t) π := by
  induction n using Nat.strong_induction_on generalizing p π with
  | h n ih =>
    by_cases tiny : n ≤ 1
    · obtain ⟨s,m,q⟩ := c 0
      have bd : RowLimit k t ≤ WidthLimit k t := by
        unfold WidthLimit; rw [Nat.succ_mul]; omega
      exact small_finish ⟨s,m.trans bd,fun x => q x (by have := g.1 x; omega)⟩
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨i,v⟩ := next_division g (by omega) l u o f
      refine interpolate_parts (row_equivalence F k (Combine i ∘ p))
        (fun x y e => rows_persist (h x y e)) ?_ ?_
      · exact fun _ m a => quiet_red r b v a (labels_shrink (combine_labels i c) m)
      intro ρ a e
      exact ih n (Nat.lt_succ_self n) (combine_order o i) v a (compact_rows v l e)

theorem grid_width [Finite X] [Fintype C] [Nonempty C] (r : Reversible F) (b : ColorCarries F E)
    (l : Fintype.card C < k) (u : 0 < t) (o : StrictLine O) (f : ¬ RichGrid O F k t) :
    TwinWidthLE E (WidthLimit k t) := by
  let _ := Fintype.ofFinite X
  obtain ⟨p,j,g,h⟩ := initial_division (F := F) o l t
  have pos := Fintype.card_pos (α := C)
  have a : Inside id (SameRow F k p) := fun x _ e =>
    (show x = _ from e) ▸ (row_equivalence F k p).refl x
  exact division_contracts r b (by omega) u f g h a
    (compact_rows h (by omega) (fun _ _ e => j e.1))

end
end SparseFO
