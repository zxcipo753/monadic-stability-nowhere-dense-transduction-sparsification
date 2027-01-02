module
public import SparseFO.LinearCovers

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {I C X : Type} {k : ℕ}

abbrev ColumnRules (I C : Type) := I × ((I → C) → C)

/-- If the selected column at index i cannot distinguish two rows that
agree on all other selections, its entry is a function of those entries. -/
theorem missing_column_rule [Nonempty C] {A : Type} (i : I)
    (p : A → I → C) (bad : ¬ ∃ x y, p x i ≠ p y i ∧ ∀ j, j ≠ i → p x j = p y j) :
    ∃ g : (I → C) → C, ∀ x, g (update (p x) i Classical.ofNonempty) = p x i := by
  let q := fun x => update (p x) i (Classical.ofNonempty : C)
  have each (v : I → C) : ∃ c : C, ∀ x, q x = v → c = p x i := by
    by_cases h : ∃ x, q x = v
    · obtain ⟨x,rfl⟩ := h
      refine ⟨p x i,fun y e => ?_⟩
      by_contra ne
      apply bad
      refine ⟨x,y,ne,fun j n => ?_⟩
      simpa [q,update_of_ne n] using congrFun e.symm j
    exact ⟨Classical.ofNonempty,fun x e => (h ⟨x,e⟩).elim⟩
  choose g h using each
  exact ⟨g,fun x => h _ x rfl⟩

/-- If every selection failed at an index, we could replace that
coordinate by an arbitrary new value and recover the old one from
the remaining coordinates, the index and its rule. -/
theorem independent_columns [Fintype I] [Fintype C] [Nonempty C] {A : I → Type}
    (F : ∀ i, A i → I → Fin k → C)
    (distinct : ∀ i, Injective (fun j => fun x => F i x i j))
    (big : Fintype.card (ColumnRules I C) < k) :
    ∃ f : I → Fin k, ∀ i, ∃ x y : A i, F i x i (f i) ≠ F i y i (f i) ∧
      ∀ j, j ≠ i → F i x j (f j) = F i y j (f j) := by
  have pos : 0 < k := Nat.zero_le _ |>.trans_lt big
  let _ : NeZero k := ⟨pos.ne'⟩
  by_contra h
  have bad (f : I → Fin k) : ∃ r : ColumnRules I C, ∀ x : A r.1,
      r.2 (update (fun j => F r.1 x j (f j)) r.1 Classical.ofNonempty) = F r.1 x r.1 (f r.1) := by
    obtain ⟨i,t⟩ := not_forall.mp (fun z => h ⟨f,z⟩)
    obtain ⟨g,e⟩ := missing_column_rule i (fun x j => F i x j (f j)) t
    exact ⟨(i,g),e⟩
  choose r hr using bad
  let code := fun z : (I → Fin k) × Fin k => (r z.1,update z.1 (r z.1).1 z.2)
  have inj : Injective code := by
    rintro ⟨f,a⟩ ⟨g,b⟩ e
    obtain ⟨u,v⟩ := Prod.mk.inj e
    have l := hr g
    rw [← u] at l v
    have eq (j) (ne : j ≠ (r f).1) : f j = g j := by
      simpa only [update_of_ne ne] using congrFun v j
    refine Prod.ext (funext fun j => ?_) (by simpa using congrFun v (r f).1)
    by_cases t : j = (r f).1
    · subst j
      apply distinct _
      funext x
      change F _ _ _ _ = F _ _ _ _
      rw [← hr f x,← l x]
      apply congrArg (r f).2
      funext m
      by_cases z : m = (r f).1
      · simp [z]
      simp [update_of_ne z,eq m z]
    exact eq j t
  have n := Fintype.card_le_of_injective code inj
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,mul_comm (Fintype.card (ColumnRules I C))] at n
  exact (not_le.mpr (Nat.mul_lt_mul_of_pos_left big (Fintype.card_pos (α := I → Fin k)))) n

def ManyColumns (F : X → X → C) (s t : Set X) (k : ℕ) :=
  ∃ y : Fin k → ↥t, Injective (fun i => fun x : ↥s => F x.val (y i).val)

def RuleCount (I C : Type) [Fintype I] [Fintype C] := Fintype.card (ColumnRules I C)

theorem select_columns [Fintype I] [Fintype C] [Nonempty C] (F : X → X → C)
    (s t : I → Set X) (h : ∀ i, ManyColumns F (s i) (t i) k)
    (big : RuleCount I C < k) :
    ∃ b : ∀ i, ↥(t i), ∀ i, ∃ x y : ↥(s i), ∀ j,
      F x.val (b j).val ≠ F y.val (b j).val ↔ i = j := by
  choose p e using h
  obtain ⟨f,w⟩ := independent_columns (A := fun i => ↥(s i))
    (fun _ x j a => F x.val (p j a).val) e big
  refine ⟨fun i => p i (f i),fun i => ?_⟩
  obtain ⟨x,y,a,b⟩ := w i
  exact ⟨x,y,fun j => ⟨fun n => by_contra fun u => n (b j (Ne.symm u)),fun eq => eq ▸ a⟩⟩

end
end SparseFO
