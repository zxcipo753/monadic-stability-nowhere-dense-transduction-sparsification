module
public import SparseFO.PartitionSteps
public import SparseFO.RowSegments

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X C : Type} {p : X → ℕ} {π : X → X} {F : X → X → C} {n t k : ℕ}

def Reversible (F : X → X → C) := ∀ x y z w, F x y = F z w → F y x = F w z
def SameRow (F : X → X → C) (k : ℕ) (p : X → ℕ) (x y : X) :=
  p x = p y ∧ ∀ z, QuietAt F k p (p x) (p z) → F x z = F y z

theorem row_equivalence (F : X → X → C) (k : ℕ) (p : X → ℕ) :
    Equivalence (SameRow F k p) := by
  refine ⟨fun _ => ⟨rfl,fun _ _ => rfl⟩,?_,?_⟩
  · intro x y h
    exact ⟨h.1.symm,fun z g => (h.2 z (by rw [h.1]; exact g)).symm⟩
  intro x y z h g
  exact ⟨h.1.trans g.1,fun w q => (h.2 w q).trans (g.2 w (by rw [← h.1]; exact q))⟩

theorem rows_persist {i : ℕ} {x y : X} (h : SameRow F k p x y) :
    SameRow F k (Combine i ∘ p) x y := by
  have sub (u : X) : SliceAt p (p u) (p u) ⊆
      SliceAt (Combine i ∘ p) ((Combine i ∘ p) u) ((Combine i ∘ p) u) :=
    fun _ e => ⟨combine_mono i e.1,combine_mono i e.2⟩
  exact ⟨congrArg (Combine i) h.1,fun z q => h.2 _ (fun e => q (rich_mono (sub x) (sub z) e))⟩

theorem reverse_rich (h : Reversible F) {s u : Set X} (g : RichCell F s u k) :
    RichCell F u s k := by
  rcases g with ⟨y,d⟩|⟨y,d⟩
  · refine .inr ⟨y,fun i j e => d (funext fun x => ?_)⟩
    exact h _ _ _ _ (congrFun e x)
  refine .inl ⟨y,fun i j e => d (funext fun x => ?_)⟩
  exact h _ _ _ _ (congrFun e x)

theorem quiet_square (r : Reversible F) (g : Inside π (SameRow F k p))
    {x y z w : X} (e : π x = π z) (u : π y = π w)
    (q : QuietAt F k p (p x) (p y)) : F x y = F z w := by
  have a := g _ _ e
  have b := g _ _ u
  apply (a.2 y q).trans
  exact r _ _ _ _ (b.2 z (by rw [← a.1]; exact fun d => q (reverse_rich r d)))

def RowLimit (k t : ℕ) := Fintype.card (RowRecord k t)
def WidthLimit (k t : ℕ) := (RowBudget t + 1) * (RowLimit k t + RowLimit k t)

theorem compact_rows [Finite X] (d : LightDivision F k t n p) (l : 2 ≤ k)
    (e : ∀ x y, SameRow F k p x y → π x = π y) : FewLabels p π (RowLimit k t) := by
  apply labels_by_code (I := RowRecord k t)
  intro a
  by_cases h : a < n
  · obtain ⟨u,v⟩ := row_record d l h
    exact ⟨u,fun x y b c g => e x y ⟨b.trans c.symm,by rw [b]; exact v x y b c g⟩⟩
  exact ⟨fun _ _ => ⟨0,by omega⟩,fun x _ b => (h (b ▸ d.1 x)).elim⟩

theorem combine_labels {m : ℕ} (i : ℕ) (h : FewLabels p π m) :
    FewLabels (Combine i ∘ p) π (m+m) := by
  intro a
  obtain ⟨s,c,e⟩ := h a
  obtain ⟨u,d,f⟩ := h (a+1)
  refine ⟨s ∪ u,(card_union_le _ _).trans (Nat.add_le_add c d),?_⟩
  intro x g
  simp only [comp_apply,Combine] at g
  split at g
  · exact mem_union_left _ (e _ g)
  exact mem_union_right _ (f _ (by omega))

/-- The rich neighbors of a part occur at cut positions. Within any
other block, the refined row types give constant interactions in both directions. -/
theorem row_neighbors (d : LightDivision F k t n p)
    (c : FewLabels p π (RowLimit k t + RowLimit k t)) (a : ℕ) (e : a < n) :
    ∃ s : Finset X, s.card ≤ WidthLimit k t ∧ ∀ y, π y ∉ s → QuietAt F k p a (p y) := by
  obtain ⟨z,u,h⟩ := d.2 a e
  choose s hs using c
  refine ⟨z.biUnion s, (union_budget (fun i => (hs i).1)).trans
    (Nat.mul_le_mul_right _ (u.trans (Nat.le_succ _))),?_⟩
  intro y m g
  obtain ⟨j,v,l,r⟩ := h _ _ le_rfl (d.1 y) g
  exact m (mem_biUnion.mpr ⟨j,v,(hs j).2 y (le_antisymm l r)⟩)

end
end SparseFO
