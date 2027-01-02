module
public import SparseFO.PairDraws

@[expose] public section
open Filter Function Finset
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {X J I : Type} {D : StructureOn L X} {M N : Set X}
  {P : Ultrafilter (Bool → X)} {v : Bool → X} {c : Bool} {n d : ℕ}
  {R : (Bool → X) → (J → X) → Prop}

def Limited (R : (Bool → X) → (J → X) → Prop) (c : Bool) (d : ℕ) :=
  ∀ y z, ∃ a : Fin d → X, ∀ u, u (!c) = y → R u z → u c ∈ Set.range a

theorem limited_thin (h : Limited R c d) : ThinAt R c := by
  intro y z
  obtain ⟨f,hf⟩ := h y z
  exact ⟨univ.image f,fun v t g => by simpa using hf v t g⟩

theorem escape_columns (h : Limited R c d) (y : X) (z : Fin n → J → X)
    {u : Fin (n*d+1) → X} (inj : Injective u) :
    ∃ j, ∀ i, ¬ R (MixAt c (u j) y) (z i) := by
  choose a ha using fun i => h y (z i)
  by_contra! bad
  choose f hf using bad
  have hit (j) := ha (f j) (MixAt c (u j) y)
    (by cases c <;> rfl) (hf j)
  simp only [MixAt,ite_true,Set.mem_range] at hit
  choose g hg using hit
  have one : Injective (fun j => (f j,g j)) := by
    intro i j e
    have t := congrArg (fun t : Fin n × Fin d => a t.1 t.2) e
    exact inj ((hg i).symm.trans (t.trans (hg j)))
  have cnt := Fintype.card_le_of_injective _ one
  simp at cnt

theorem over_forall [Finite J] {R : (J ⊕ I → X) → Prop} (h : Over D M R) :
    Over D M (fun a => ∀ w, R (Sum.elim w a)) :=
  over_congr (over_not (over_ex (over_not h))) (fun _ => by simp)

def NextTest (R : (Bool → X) → (J → X) → Prop) (T : (PairRow (n+1) → X) → Prop)
    (w : PairRow n → X) :=
  ∀ z : Fin n × J → X, ∃ u, T (MoreRow u w) ∧ ∀ i, ¬ R u (fun j => z (i,j))

theorem next_over [Finite J] (hr : BinaryOver D ∅ R) {T : (PairRow (n+1) → X) → Prop}
    (ht : Over D ∅ T) : Over D ∅ (NextTest R T) := by
  let B := Bool ⊕ ((Fin n × J) ⊕ PairRow n)
  let f : PairRow (n+1) → B := fun i =>
    Fin.cases (.inl i.2) (fun j => .inr (.inr (j,i.2))) i.1
  have q (i : Fin n) := over_not (over_slice hr (Sum.inl : Bool → B)
    (fun j => Sum.inr (Sum.inl (i,j))))
  apply over_congr (over_forall (over_ex (over_and (over_pre ht f) (over_all q))))
  intro w
  apply forall_congr'
  intro z
  apply exists_congr
  intro u
  have eq : Sum.elim u (Sum.elim z w) ∘ f = MoreRow u w := by
    funext i
    rcases i with ⟨j,c⟩
    cases j using Fin.cases <;> rfl
  rw [eq]
  exact Iff.rfl

theorem prefix_last {T : (PairRow (n+1) → X) → Prop}
    (t : Traces D M v P) (ht : Over D ∅ T) (hit : Mean (PrefixDraw P (n+1)) T) :
    Mean (PrefixDraw P n) (fun w => T (MoreRow v w)) := by
  rw [prefix_step] at hit
  apply Eventually.mono ((prefix_inside t.1 n).and hit)
  rintro w ⟨hw,h⟩
  let f : PairRow (n+1) → PairRow n ⊕ Bool := fun i =>
    Fin.cases (.inr i.2) (fun j => .inl (j,i.2)) i.1
  have g : Over D M (fun u => T (MoreRow u w)) := by
    apply over_congr (over_fix (larger_base ht (Set.empty_subset M)) f hw)
    intro u
    have eq : Sum.elim w u ∘ f = MoreRow u w := by
      funext i
      rcases i with ⟨j,k⟩
      cases j using Fin.cases <;> rfl
    rw [eq]
  exact (t.2 _ g).mpr h

variable [Nonempty X]

theorem next_large {T : (PairRow (n+1) → X) → Prop}
    (law : Splits (PowerModel D (PrefixDraw P n)) (DiagonalAt (PrefixDraw P n) '' N))
    (t : Traces D M v P) (out : v c ∉ N) (pair : ApartAt D N (v c) (v (!c)))
    (free : ∀ e, ApartAt (PowerModel D P) (DiagonalAt P '' N)
      (DiagonalAt P (v c)) (LiftBlock P id e)) (fin : Limited R c d)
    (ht : Over D ∅ T) (hit : Mean (PrefixDraw P (n+1)) T) :
    Mean (PrefixDraw P n) (NextTest R T) := by
  obtain ⟨q,diff,g⟩ := vary_last ht law out pair free (prefix_last t ht hit)
  obtain ⟨a,inj,yes⟩ := large_distinct (fun w => w ()) diff g (n*d+1)
  choose u hu ev using yes
  have one : Injective u := fun i j e => inj ((hu i).trans ((congrArg _ e).trans (hu j).symm))
  apply Eventually.mono (eventually_all.mpr ev)
  intro w hw z
  obtain ⟨j,hj⟩ := escape_columns fin (v (!c)) (fun i k => z (i,k)) one
  exact ⟨_,hw j,hj⟩

/-- The induction keeps an arbitrary large definable condition on the
row list. The shortened condition quantifies over all old columns. -/
theorem prefix_ladder [Finite J] (law : ∀ m, Splits (PowerModel D (PrefixDraw P m))
      (DiagonalAt (PrefixDraw P m) '' N))
    (t : Traces D M v P) (out : v c ∉ N) (pair : ApartAt D N (v c) (v (!c)))
    (free : ∀ e, ApartAt (PowerModel D P) (DiagonalAt P '' N)
      (DiagonalAt P (v c)) (LiftBlock P id e))
    (hr : BinaryOver D ∅ R) (fin : Limited R c d) (n : ℕ)
    (T : (PairRow n → X) → Prop) (ht : Over D ∅ T) (hit : Mean (PrefixDraw P n) T)
    (common : ∀ w, T w → ∃ z, ∀ i, R (RowPair w i) z) :
    ∃ w, T w ∧ ∃ z : Fin n → J → X, ∀ i j, R (RowPair w i) (z j) ↔ j ≤ i := by
  induction n with
  | zero =>
    obtain ⟨w,h⟩ := Eventually.exists hit
    exact ⟨w,h,Fin.elim0,fun i => i.elim0⟩
  | succ n ih =>
    have ev := next_large (law n) t out pair free fin ht hit
    have comm (w) (hw : NextTest R T w) : ∃ z, ∀ i, R (RowPair w i) z := by
      obtain ⟨u,h,_⟩ := hw (fun _ => v c)
      obtain ⟨z,g⟩ := common _ h
      exact ⟨z,fun i => g i.succ⟩
    obtain ⟨w,hw,z,hz⟩ := ih _ (next_over hr ht) ev comm
    obtain ⟨u,h,miss⟩ := hw (fun t => z t.1 t.2)
    obtain ⟨y,all⟩ := common _ h
    refine ⟨_,h,Fin.cons y z,?_⟩
    intro i j
    cases j using Fin.cases with
    | zero => exact iff_of_true (all i) (Fin.zero_le i)
    | succ j =>
      cases i using Fin.cases with
      | zero => exact iff_of_false (miss j) (Nat.not_succ_le_zero _)
      | succ i => exact (hz i j).trans Fin.succ_le_succ_iff.symm

theorem fiber_ladders [Finite J] (law : ∀ m, Splits (PowerModel D (PrefixDraw P m))
      (DiagonalAt (PrefixDraw P m) '' N))
    (t : Traces D M v P) (out : v c ∉ N) (pair : ApartAt D N (v c) (v (!c)))
    (free : ∀ e, ApartAt (PowerModel D P) (DiagonalAt P '' N)
      (DiagonalAt P (v c)) (LiftBlock P id e))
    (hr : BinaryOver D ∅ R) (fin : Limited R c d) {z : J → X} (hit : Mean P (fun u => R u z)) (n : ℕ) :
    Ladder R n := by
  let T := fun w : PairRow n → X => ∃ z, ∀ i, R (RowPair w i) z
  have ht : Over D ∅ T := over_ex (over_all (fun i => over_slice hr
    (fun c => .inr (i,c)) Sum.inl))
  have ev : Mean (PrefixDraw P n) T := by
    have q (i : Fin n) := (prefix_marginal P i (fun u => R u z)).mpr hit
    exact (eventually_all.mpr q).mono fun _ h => ⟨z,h⟩
  obtain ⟨w,_,a,h⟩ := prefix_ladder law t out pair free hr fin n T ht ev (fun _ => id)
  exact ⟨RowPair w ∘ Fin.rev,a ∘ Fin.rev,fun i j => (h _ _).trans Fin.rev_le_rev⟩

end SparseFO
