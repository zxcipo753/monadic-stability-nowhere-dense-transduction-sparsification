module
public import SparseFO.StableEncoder

@[expose] public section
open Function Filter Finset
open Encodable
namespace SparseFO
section

variable {n : ℕ} {Y : Type}

structure RowTests (n : ℕ) where
  live : Fin n → Bool
  same : Fin n → Fin n → Bool

def FirstRow (T : RowTests n) (i : Fin n) :=
  T.live i && (List.finRange n).all fun j => ! (decide (j < i) && T.same j i)

abbrev KeptRow (T : RowTests n) := {i // FirstRow T i = true}

theorem first_row (T : RowTests n) (i : Fin n) :
    FirstRow T i = true ↔ T.live i = true ∧ ∀ j < i, T.same j i ≠ true := by
  simp [FirstRow,List.all_eq_true]
  intro _
  exact ⟨fun h j t => (h j).resolve_left t.not_ge,fun h j => (le_or_gt i j).imp_right (h j)⟩

structure RowsCorrect (T : RowTests n) (R : Fin n → Y → Prop) : Prop where
  live : ∀ i, T.live i = true ↔ ∃ x, R i x
  same : ∀ i j, T.same i j = true ↔ ∃ x, R i x ∧ R j x
  onto : ∀ y, ∃ i, R i y
  unique : ∀ i x y, R i x → R i y → x = y

variable {T : RowTests n} {R : Fin n → Y → Prop} (h : RowsCorrect T R)

noncomputable def RowValue (h : RowsCorrect T R) (i : KeptRow T) :=
  ((h.live i.val).mp ((first_row _ _).mp i.property).1).choose

theorem row_value (i : KeptRow T) : R i.val (RowValue h i) :=
  ((h.live i.val).mp ((first_row _ _).mp i.property).1).choose_spec

theorem row_minimal (i : KeptRow T) {j : Fin n} (t : R j (RowValue h i)) : i.val ≤ j :=
  le_of_not_gt fun e => ((first_row _ _).mp i.property).2 j e
    ((h.same _ _).mpr ⟨_,t,row_value h _⟩)

theorem row_bijection : Bijective (RowValue h) := by
  constructor
  · intro i j e
    exact Subtype.ext (le_antisymm (row_minimal h i (e.symm ▸ row_value h j))
      (row_minimal h j (e ▸ row_value h i)))
  intro y
  classical
  let S := Finset.univ.filter (fun i => R i y)
  have ne : S.Nonempty := by
    obtain ⟨i,t⟩ := h.onto y
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,t⟩⟩
  let i := S.min' ne
  have e : R i y := (mem_filter.mp (S.min'_mem ne)).2
  have kept : FirstRow T i = true := by
    rw [first_row]
    refine ⟨(h.live i).mpr ⟨_,e⟩,?_⟩
    intro j lt p
    obtain ⟨z,t,u⟩ := (h.same _ _).mp p
    cases h.unique i _ _ u e
    exact lt.not_ge (S.min'_le j (mem_filter.mpr ⟨mem_univ _,t⟩))
  exact ⟨⟨i,kept⟩,h.unique _ _ _ (row_value h _) e⟩

end
end SparseFO
