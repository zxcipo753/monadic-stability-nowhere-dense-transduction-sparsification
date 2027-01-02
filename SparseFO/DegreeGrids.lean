module
public import SparseFO.DegreeCovers
public import SparseFO.OrderedDichotomy

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X : Type} {E O : X → X → Prop} {k t d m n : ℕ} {p : X → ℕ}

def TouchBox (E : X → X → Prop) (p : X → ℕ) : BoxTest := fun a b c d =>
  ∃ x y, x ∈ SliceAt p a b ∧ y ∈ SliceAt p c d ∧ E x y

def AdjacencyColor (E : X → X → Prop) (x y : X) (_ : Unit) := E x y

theorem many_edges [Finite X] (s : Simple E) (deg : MaxDegree E d) (l : 2 ≤ k)
    {U V : Set X} (h : ¬ RichCell (AdjacencyColor E) U V k)
    (x y : Fin m → X) (inj : Injective x)
    (w : ∀ i, x i ∈ U ∧ y i ∈ V ∧ E (x i) (y i)) : m ≤ k*d := by
  obtain ⟨a,g⟩ := tiny_code (by omega : 0 < k) h
  let code := a ∘ x
  have limit (j : Fin k) : ∃ z : Finset X, z.card ≤ d ∧ ∀ i, code i = j → x i ∈ z := by
    by_cases hit : ∃ i, code i = j
    · obtain ⟨i,rfl⟩ := hit
      obtain ⟨z,c,e⟩ := deg (y i)
      refine ⟨z,c,fun u b => e _ (s.2 _ _ ?_)⟩
      have v : E (x u) (y i) = E (x i) (y i) :=
        congrFun (g _ _ (w u).1 (w i).1 b _ (w i).2.1) ()
      exact v.mpr (w i).2.2
    exact ⟨∅,by simp,fun i q => (hit ⟨i,q⟩).elim⟩
  choose z hz using limit
  have sub : univ.image x ⊆ univ.biUnion z := by
    intro u e
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    exact mem_biUnion.mpr ⟨code i,mem_univ _,(hz _).2 _ rfl⟩
  have c := (card_le_card sub).trans (union_budget (fun j => (hz j).1))
  simpa only [card_image_of_injective _ inj,card_univ,Fintype.card_fin] using c

def GroupSpan (q : 0 < m) (u : Windows n (m*t)) : Windows n t :=
  fun i => ((u ⟨m*i.val,lt_of_le_of_lt (Nat.le_add_right _ _) (tip_lt q i.isLt)⟩).1,
    (u ⟨Tip m i.val,tip_lt q i.isLt⟩).2)

def InnerIndex (i : Fin t) (a : Fin m) : Fin (m*t) :=
  ⟨m*i.val+a.val,lt_of_lt_of_le (by rw [Nat.mul_succ]; omega : m*i.val+a.val < m*(i.val+1))
    (Nat.mul_le_mul_left _ i.isLt)⟩

theorem slot_spanned {u : Windows n (m*t)} (h : Spaced u) (q : 0 < m) (i : Fin t)
    {a : Fin (m*t)} (r : m*i.val ≤ a.val) (v : a.val ≤ Tip m i.val) :
    (GroupSpan q u i).1.val ≤ (u a).1.val ∧ (u a).2.val ≤ (GroupSpan q u i).2.val := by
  let b : Fin (m*t) := ⟨m*i.val,lt_of_le_of_lt (Nat.le_add_right _ _) (tip_lt q i.isLt)⟩
  let c : Fin (m*t) := ⟨Tip m i.val,tip_lt q i.isLt⟩
  change (u b).1.val ≤ _ ∧ _ ≤ (u c).2.val
  constructor
  · rcases (show b ≤ a from r).eq_or_lt with rfl|l
    · exact le_rfl
    exact (h.1 b).trans (h.2 b a l).le
  rcases (show a ≤ c from v).eq_or_lt with e|l
  · rw [e]
  exact (h.2 a c l).le.trans (h.1 c)

theorem grouped_windows {u : Windows n (m*t)} (h : Spaced u) (q : 0 < m) :
    Spaced (GroupSpan q u) := by
  constructor
  · intro i
    let a := InnerIndex i (⟨0,q⟩ : Fin m)
    have e := slot_spanned h q i (a := a) le_rfl (Nat.le_add_right _ _)
    exact e.1.trans ((h.1 a).trans e.2)
  intro i j e
  exact h.2 _ _ (tip_lt q (show i.val < j.val from e))

theorem degree_boxes [Finite X] (s : Simple E) (deg : MaxDegree E d) (l : 2 ≤ k)
    (o : RunsInOrder p O) (z : 0 < t) (no : ¬ RichGrid O (AdjacencyColor E) k t) :
    AvoidBoxes ((k*d+1)*t) (TouchBox E p) := by
  intro n m u v a b g
  let r := k*d+1
  have q : 0 < r := Nat.succ_pos _
  let U := GroupSpan q u
  let V := GroupSpan q v
  have h (i j : Fin t) : MatrixBox (AdjacencyColor E) k p
      (U i).1.val (U i).2.val (V j).1.val (V j).2.val := by
    by_contra bad
    choose x y hx hy e using fun l : Fin r => g (InnerIndex i l) (InnerIndex j (⟨0,q⟩ : Fin r))
    have inj : Injective x := by
      have lt (c f : Fin r) (w : c < f) : p (x c) < p (x f) :=
        lt_of_le_of_lt (hx c).2 ((a.2 _ _ (show InnerIndex i c < InnerIndex i f from
          Nat.add_lt_add_left w _)).trans_le (hx f).1)
      exact fun _ _ eq => by
        by_contra ne
        exact (lt_or_gt_of_ne ne).elim (fun u => (lt _ _ u).ne (congrArg p eq))
          (fun u => (lt _ _ u).ne (congrArg p eq.symm))
    have w := slot_spanned b q j (a := InnerIndex j (⟨0,q⟩ : Fin r)) le_rfl (Nat.le_add_right _ _)
    apply (Nat.not_succ_le_self (k*d))
    apply many_edges s deg l bad x y inj
    intro c
    have f := slot_spanned a q i (a := InnerIndex i c) (Nat.le_add_right _ _)
      (Nat.add_le_add_left (by omega : c.val ≤ r-1) _)
    exact ⟨slice_mono f.1 f.2 (hx c),slice_mono w.1 w.2 (hy c),e c⟩
  exact matrix_boxes no l z o U V (grouped_windows a q) (grouped_windows b q) h

end
end SparseFO
