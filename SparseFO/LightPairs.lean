module
public import SparseFO.LinearPiercing
public import SparseFO.GridExclusion

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X C : Type} {n k t : ℕ} {P : BoxTest} {O : X → X → Prop}
  {F : X → X → C} {p : X → ℕ}

def Doubled (P : BoxTest) : BoxTest := fun a b x y => P (2*a) (Tip 2 b) x y
def RowBudget (t : ℕ) := 3 * LinearFactor t

theorem light_pair (w : Widens P) (f : AvoidBoxes t P) (big : 2 ≤ n) :
    ∃ i, i+1 < n ∧ ∃ s : Finset ℕ, s.card ≤ RowBudget t ∧ Pierces n (P i (i+1)) s := by
  have a : Widens (Doubled P) := fun _ _ _ _ _ _ _ _ l r g h =>
    w _ _ _ _ _ _ _ _ (Nat.mul_le_mul_left _ l) (tip_mono _ r) g h
  have b : AvoidBoxes t (Doubled P) :=
    fun _ _ u v q => f _ _ (batch_spaced (b := 2) (by decide) u) v q
  obtain ⟨s,c,d⟩ := linear_pins a b n
  let S := fun j => s.filter fun z => z.1 = j
  have e : ∃ j < n/2, (S j).card ≤ RowBudget t := by
    by_contra! bad
    have z : (n/2) * (RowBudget t + 1) ≤ ∑ j ∈ range (n/2), (S j).card := by
      simpa using sum_le_sum (s := range (n/2)) (fun j m => Nat.succ_le_of_lt (bad j (mem_range.mp m)))
    unfold S at z
    rw [sum_card_fiberwise_eq_card_filter] at z
    have r := z.trans ((card_filter_le _ _).trans c)
    have y := Nat.mul_le_mul_right (LinearFactor t) (show n ≤ n/2*3 by omega)
    unfold RowBudget at r
    rw [Nat.mul_add,← Nat.mul_assoc] at r
    omega
  obtain ⟨j,m,g⟩ := e
  refine ⟨2*j,by omega,(S j).image Prod.snd,card_image_le.trans g,?_⟩
  intro x y l r h
  obtain ⟨z,v,u⟩ := d j x y (by omega) l r h
  exact ⟨z,mem_image.mpr ⟨(j,z),mem_filter.mpr ⟨v,rfl⟩,rfl⟩,u⟩

def SliceAt (p : X → ℕ) (a b : ℕ) := {x | a ≤ p x ∧ p x ≤ b}

def MatrixBox (F : X → X → C) (k : ℕ) (p : X → ℕ) : BoxTest :=
  fun a b x y => RichCell F (SliceAt p a b) (SliceAt p x y) k

theorem many_mono {s s' u u' : Set X} (a : s ⊆ s') (b : u ⊆ u')
    (h : ManyColumns F s u k) : ManyColumns F s' u' k := by
  obtain ⟨y,d⟩ := h
  refine ⟨fun i => ⟨(y i).val,b (y i).property⟩,fun i j g => d ?_⟩
  funext x
  exact congrFun g ⟨x.val,a x.property⟩

theorem rich_mono {s s' u u' : Set X} (a : s ⊆ s') (b : u ⊆ u')
    (h : RichCell F s u k) : RichCell F s' u' k :=
  h.imp (many_mono a b) (many_mono b a)

theorem slice_mono {i j a b : ℕ} (l : i ≤ a) (r : b ≤ j) : SliceAt p a b ⊆ SliceAt p i j :=
  fun _ e => ⟨l.trans e.1,e.2.trans r⟩

theorem matrix_widens (F : X → X → C) (k : ℕ) (p : X → ℕ) : Widens (MatrixBox F k p) :=
  fun _ _ _ _ _ _ _ _ a b c d => rich_mono (slice_mono a b) (slice_mono c d)

theorem many_occupied {s u : Set X} (h : ManyColumns F s u k) (g : 2 ≤ k) :
    s.Nonempty ∧ u.Nonempty := by
  obtain ⟨y,d⟩ := h
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,by omega⟩
  refine ⟨?_,(y i).val,(y i).property⟩
  by_contra e
  have eq : i = j := d (funext fun x => (e ⟨x.val,x.property⟩).elim)
  exact Nat.zero_ne_one (congrArg Fin.val eq)

theorem rich_occupied {s u : Set X} (h : RichCell F s u k) (g : 2 ≤ k) :
    s.Nonempty ∧ u.Nonempty :=
  h.elim (fun e => many_occupied e g) (fun e => (many_occupied e g).symm)

def RunsInOrder (p : X → ℕ) (O : X → X → Prop) := ∀ x y, p x < p y → O x y

def WindowSlices {m : ℕ} (p : X → ℕ) (u : Windows m t) (j : ℕ) : Set X :=
  if h : j < t then SliceAt p (u ⟨j,h⟩).1.val (u ⟨j,h⟩).2.val else ∅

theorem ordered_windows {m : ℕ} {u : Windows m t} (h : RunsInOrder p O) (g : Spaced u)
    (q : ∀ i, (SliceAt p (u i).1.val (u i).2.val).Nonempty) :
    OrderedStrips O (WindowSlices p u) t := by
  constructor
  · intro i e; simpa [WindowSlices,e] using q ⟨i,e⟩
  intro i j d e x a y b
  have l := d.trans e
  simp only [WindowSlices,l,e,↓reduceDIte,SliceAt,Set.mem_ofPred_eq] at a b
  exact h x y (lt_of_le_of_lt a.2 ((g.2 ⟨i,l⟩ ⟨j,e⟩ d).trans_le b.1))

theorem matrix_boxes (f : ¬ RichGrid O F k t) (l : 2 ≤ k) (pos : 0 < t)
    (h : RunsInOrder p O) : AvoidBoxes t (MatrixBox F k p) := by
  intro m n u v a b q
  let z : Fin t := ⟨0,pos⟩
  refine f ⟨_,_,ordered_windows h a (fun i => (rich_occupied (q i z) l).1),
    ordered_windows h b (fun j => (rich_occupied (q z j) l).2),?_⟩
  intro i j e d
  simpa only [WindowSlices,e,d,↓reduceDIte,MatrixBox] using q ⟨i,e⟩ ⟨j,d⟩

end
end SparseFO
