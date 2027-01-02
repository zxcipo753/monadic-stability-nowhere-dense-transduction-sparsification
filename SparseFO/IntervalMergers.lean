module
public import SparseFO.LightPairs

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X C : Type} {k n t i : ℕ} {p : X → ℕ} {O : X → X → Prop} {F : X → X → C}

def Combine (i a : ℕ) := if a ≤ i then a else a-1
def FirstOld (i a : ℕ) := if a ≤ i then a else a+1
def LastOld (i a : ℕ) := if a < i then a else a+1

theorem combine_span {x a b : ℕ} :
    a ≤ Combine i x ∧ Combine i x ≤ b ↔ FirstOld i a ≤ x ∧ x ≤ LastOld i b := by
  unfold Combine FirstOld LastOld; split_ifs <;> omega

theorem combined_slice (i a b : ℕ) (p : X → ℕ) :
    SliceAt (Combine i ∘ p) a b = SliceAt p (FirstOld i a) (LastOld i b) :=
  Set.ext fun _ => combine_span

theorem combine_mono (i : ℕ) : Monotone (Combine i) := by
  intro x y e
  unfold Combine; split_ifs <;> omega

theorem combine_order (h : RunsInOrder p O) (i : ℕ) : RunsInOrder (Combine i ∘ p) O :=
  fun _ _ g => h _ _ (lt_of_not_ge (fun e => g.not_ge (combine_mono i e)))

def LightDivision (F : X → X → C) (k t n : ℕ) (p : X → ℕ) :=
  (∀ x, p x < n) ∧ ∀ a, a < n → ∃ s : Finset ℕ, s.card ≤ RowBudget t ∧
    Pierces n (MatrixBox F k p a a) s

theorem combine_light (h : LightDivision F k t (n+1) p) (g : i < n)
    (e : ∃ s : Finset ℕ, s.card ≤ RowBudget t ∧ Pierces (n+1) (MatrixBox F k p i (i+1)) s) :
    LightDivision F k t n (Combine i ∘ p) := by
  constructor
  · intro x; have := h.1 x; simp only [comp_apply,Combine]; split <;> omega
  intro a ha
  have z : ∃ s : Finset ℕ, s.card ≤ RowBudget t ∧
      Pierces (n+1) (MatrixBox F k p (FirstOld i a) (LastOld i a)) s := by
    rcases lt_trichotomy a i with d|rfl|d
    · simpa [FirstOld,LastOld,d,d.le] using h.2 a (by omega)
    · simpa [FirstOld,LastOld] using e
    simpa [FirstOld,LastOld,d.not_ge,d.not_gt] using h.2 (a+1) (by omega)
  obtain ⟨s,c,m⟩ := z
  refine ⟨s.image (Combine i),card_image_le.trans c,?_⟩
  intro x y l r w
  simp only [MatrixBox,combined_slice] at w
  obtain ⟨j,u,v⟩ := m (FirstOld i x) (LastOld i y)
    (by unfold FirstOld LastOld; split_ifs <;> omega) (by unfold LastOld; split <;> omega) w
  exact ⟨_,mem_image_of_mem _ u,combine_span.mpr v⟩

theorem next_division (h : LightDivision F k t (n+1) p) (q : 0 < n)
    (l : 2 ≤ k) (d : 0 < t) (g : RunsInOrder p O) (f : ¬ RichGrid O F k t) :
    ∃ i, LightDivision F k t n (Combine i ∘ p) := by
  obtain ⟨i,a,b⟩ := light_pair (matrix_widens _ _ _) (matrix_boxes f l d g) (n := n+1) (by omega)
  exact ⟨i,combine_light h (by omega) b⟩

theorem number_line [Fintype X] (h : StrictLine O) :
    ∃ p : X → ℕ, Injective p ∧ RunsInOrder p O ∧ ∀ x, p x < Fintype.card X := by
  let s := fun x => univ.filter fun y => O y x
  let p := fun x => (s x).card
  have lt (x y) (a : O x y) : p x < p y := by
    apply card_lt_card
    exact ⟨fun z t => mem_filter.mpr ⟨mem_univ _,h.2.1 _ _ _ (mem_filter.mp t).2 a⟩,
      fun g => h.1 x (mem_filter.mp (g (mem_filter.mpr ⟨mem_univ _,a⟩))).2⟩
  refine ⟨p,?_,?_,?_⟩
  · intro x y e
    by_contra ne
    exact (h.2.2 x y ne).elim (fun d => (lt _ _ d).ne e) (fun d => (lt _ _ d).ne' e)
  · intro x y e
    exact (h.2.2 x y (fun z => e.ne (congrArg p z))).resolve_right fun a => e.not_ge (lt _ _ a).le
  intro x
  rw [← card_univ]
  exact card_lt_card ⟨subset_univ _,fun g => h.1 x (mem_filter.mp (g (mem_univ x))).2⟩

theorem small_row [Fintype C] [Nonempty C] {s u : Set X}
    (one : ∀ a b, a ∈ s → b ∈ s → a = b) (h : Fintype.card C < k) :
    ¬ RichCell F s u k := by
  have pos := Fintype.card_pos (α := C)
  rintro (⟨y,d⟩|⟨y,d⟩)
  · by_cases e : s.Nonempty
    · obtain ⟨z,hz⟩ := e
      have inj : Injective (fun i => F z (y i).val) := by
        intro i j a
        apply d; funext x
        simp only [one x.val z x.property hz]
        exact a
      exact h.not_ge (by simpa using Fintype.card_le_of_injective _ inj)
    exact e (many_occupied ⟨y,d⟩ (by omega : 2 ≤ k) (F := F) (s := s) (u := u)).1
  have e : (⟨0,by omega⟩ : Fin k) = ⟨1,by omega⟩ := by
    apply d; funext x
    exact congrArg (fun z => F z x.val) (one _ _ (y _).property (y _).property)
  exact Nat.zero_ne_one (congrArg Fin.val e)

theorem initial_division [Fintype X] [Fintype C] [Nonempty C]
    (o : StrictLine O) (h : Fintype.card C < k) (t : ℕ) :
    ∃ p : X → ℕ, Injective p ∧ RunsInOrder p O ∧ LightDivision F k t (Fintype.card X) p := by
  obtain ⟨p,a,g,m⟩ := number_line o
  refine ⟨p,a,g,m,fun i _ => ⟨∅,by simp,?_⟩⟩
  intro x y _ _ q
  exact (small_row (s := SliceAt p i i) (fun u v r d =>
    a ((le_antisymm r.2 r.1).trans (le_antisymm d.1 d.2))) h q).elim

end
end SparseFO
