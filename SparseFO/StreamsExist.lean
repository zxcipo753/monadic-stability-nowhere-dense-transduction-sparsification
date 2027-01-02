module
public import SparseFO.Marginals
public import SparseFO.SmallHull
public import SparseFO.Boards

@[expose] public section
open Filter Finset
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {X Y A : Type} {D : StructureOn L X} {M : Set X}
  {U : Ultrafilter (StreamIndex → X)} {s : StreamIndex → X} {P : StreamIndex → Ultrafilter X}

def ListStream (D : StructureOn L X) (M : Set X) (s : StreamIndex → X)
    (P : StreamIndex → Ultrafilter X) :=
  (∀ i, Mean (P i) (· ∈ M)) ∧
  ∀ n (f : Fin n → StreamIndex), Function.Injective f → ∀ R, Over D M R →
    (R (s ∘ f) ↔ OrderedMean X n (P ∘ f) R)

def FullStream (D : StructureOn L X) (M : Set X) (s : StreamIndex → X)
    (P : StreamIndex → Ultrafilter X) :=
  ListStream D M s P ∧
  ∀ n m (f : Fin n → StreamIndex) (g : Fin m → StreamIndex), Function.Injective f →
    Function.Injective g → (∀ i j, f i ≠ g j) → ∀ R, BinaryOver D M R →
    (R (s ∘ f) (s ∘ g) ↔ OrderedMean X n (P ∘ f) (fun x => OrderedMean X m (P ∘ g) (R x)))

def StreamValues (U : Ultrafilter (StreamIndex → X)) :=
  LiftBlock U (id : (StreamIndex → X) → _)

theorem ordered_map (g : X → Y) (n : ℕ) (p : Fin n → Ultrafilter X)
    (R : (Fin n → Y) → Prop) :
    OrderedMean Y n (fun i => (p i).map g) R ↔ OrderedMean X n p (fun v => R (g ∘ v)) := by
  induction n with
  | zero =>
    have eq : g ∘ (Fin.elim0 : Fin 0 → X) = Fin.elim0 := funext fun i => i.elim0
    simp [OrderedMean,eq]
  | succ n ih =>
    rw [OrderedMean,OrderedMean]
    unfold Mean
    rw [Ultrafilter.coe_map,eventually_map]
    apply eventually_congr
    apply Eventually.of_forall
    intro x
    have eq (v : Fin n → X) : g ∘ Fin.cons x v = Fin.cons (g x) (g ∘ v) :=
      by funext i; cases i using Fin.cases <;> rfl
    simp only [eq]
    exact ih (p ∘ Fin.succ) _

theorem realize_draws [Nonempty X] (stable : StableTests D) (base : ∀ i, Mean (P i) (· ∈ M))
    (sample : ∀ i, Resamples D M P U i) :
    FullStream (PowerModel D U) (DiagonalAt U '' M) (StreamValues U)
      (fun i => (P i).map (DiagonalAt U)) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    simp only [Mean,Ultrafilter.coe_map,eventually_map]
    exact Eventually.mono (base i) fun _ h => ⟨_,h,rfl⟩
  · intro n f inj R h
    obtain ⟨S,hS,e⟩ := power_down U h
    have same : (fun x => R (DiagonalAt U ∘ x)) = S :=
      funext fun x => propext ((e (fun _ => x)).trans (mean_const U _))
    apply (e (fun v => v ∘ f)).trans
    apply (ordered_draws stable base sample f inj hS).trans
    rw [← same]
    exact (ordered_map (DiagonalAt U) n (P ∘ f) R).symm
  intro n m f g hf hg sep R h
  obtain ⟨S,hS,e⟩ := power_down U h
  let T := fun a b => S (Sum.elim a b)
  have ht : BinaryOver D M T := by
    have eta (v : Fin n ⊕ Fin m → X) : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v :=
      by funext i; cases i <;> rfl
    simpa only [BinaryOver,T,eta] using hS
  apply (e (fun v => Sum.elim (v ∘ f) (v ∘ g))).trans
  apply (two_blocks stable base sample f g hf hg sep ht).trans
  apply Iff.symm
  apply (ordered_map (DiagonalAt U) n (P ∘ f) _).trans
  suffices eq : (fun x => OrderedMean (PowerSpace U X) m (fun j => (P (g j)).map (DiagonalAt U))
      (R (DiagonalAt U ∘ x))) = (fun a => OrderedMean X m (P ∘ g) (T a)) by
    exact iff_of_eq (congrArg (OrderedMean X n (P ∘ f)) eq)
  funext x
  apply propext
  apply (ordered_map (DiagonalAt U) m (P ∘ g) _).trans
  have same : (fun y => R (DiagonalAt U ∘ x) (DiagonalAt U ∘ y)) = T x := by
    funext y
    exact propext ((e (fun _ => Sum.elim x y)).trans (mean_const U _))
  rw [same]


theorem diagonal_elementary [Nonempty X] (U : Ultrafilter A) (D : StructureOn L X) :
    Function.Injective (DiagonalAt (W := X) U) ∧
      (∀ (I J : Type) (p : RealFO L J I) (m : J → Finset X) (a : I → X),
        RealSat (PowerModel D U) p (fun j => (m j).image (DiagonalAt U)) (DiagonalAt U ∘ a) ↔
          RealSat D p m a) := by
  exact ⟨diag_inj U,fun _ _ p m a =>
    (power_truth U p _ (fun _ => m) (constant_marks U m) (fun _ => a)).trans (mean_const U _)⟩

theorem stream_hull [Countable X] [Nonempty X] [∀ n, Countable (L n)]
    (U : Ultrafilter (StreamIndex → X)) (D : StructureOn L X) :
    ∃ S, S.Countable ∧ ElementaryBase (PowerModel D U) S ∧
      (∀ x, DiagonalAt U x ∈ S) ∧ ∀ i, StreamValues U i ∈ S := by
  let _ : Nonempty (PowerSpace U X) := ⟨StreamValues U (false,0)⟩
  obtain ⟨S,h,c,e⟩ := small_hull (PowerModel D U) _
    ((Set.countable_range (DiagonalAt U)).union (Set.countable_range (StreamValues U)))
  exact ⟨S,c,e,fun x => h (Or.inl ⟨x,rfl⟩),fun i => h (Or.inr ⟨i,rfl⟩)⟩

def Axis (c : Bool) (s : StreamIndex → X) (i : ℕ) := s (c,i)

def PairTest (D : StructureOn L X) (M : Set X) (R : X → X → Prop) :=
  BinaryOver D M fun a b : Unit → X => R (a ()) (b ())

theorem joint_marginals {p q : Ultrafilter X}
    (h : FullStream D M s (PairFilters p q)) :
    JointPairs {R | PairTest D M R} (Axis false s) (Axis true s) p q := by
  intro u v R hr
  let f : Fin 2 → StreamIndex := Fin.cons (false,u) (fun _ : Fin 1 => (true,v))
  have inj : Function.Injective f := by
    intro i j eq
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · exact (Bool.false_ne_true (congrArg Prod.fst eq)).elim
    · exact (Bool.false_ne_true (congrArg Prod.fst eq.symm)).elim
    exact congrArg Fin.succ (Subsingleton.elim ..)
  let σ : Unit ⊕ Unit → Fin 2 := Sum.elim (fun _ => 0) (fun _ => 1)
  exact h.1.2 _ f inj (fun w => R (w 0) (w 1)) (over_pre hr σ)

theorem stream_pairs [Nonempty X] (stable : StableTests D)
    {a b : X} (ind : IndependentOver D M (Point a) (Point b)) :
    ∃ (U : Ultrafilter (StreamIndex → X)) (p q : Ultrafilter (PowerSpace U X)),
      StreamValues U (false,0) = DiagonalAt U a ∧ StreamValues U (true,0) = DiagonalAt U b ∧
      FullStream (PowerModel D U) (DiagonalAt U '' M) (StreamValues U) (PairFilters p q) ∧
      JointPairs {R | PairTest (PowerModel D U) (DiagonalAt U '' M) R}
        (Axis false (StreamValues U)) (Axis true (StreamValues U)) p q := by
  obtain ⟨p,q,hp,hq,t⟩ := ind
  obtain ⟨m,hm⟩ := hp.1.exists
  obtain ⟨U,fix,sample⟩ := anchored_draws stable (hm ()) hp hq t
  let l := p.map (· ())
  let r := q.map (· ())
  have base (i) : Mean (PairFilters l r i) (· ∈ M) := by
    rcases i with ⟨_|_,j⟩ <;> simp only [l,r,PairFilters,Bool.false_eq_true,↓reduceIte,
      Mean,Ultrafilter.coe_map,eventually_map]
    · exact hp.1.mono fun _ hx => hx ()
    exact hq.1.mono fun _ hx => hx ()
  have same : (fun i => (PairFilters l r i).map (DiagonalAt U)) =
      PairFilters (l.map (DiagonalAt U)) (r.map (DiagonalAt U)) := by
    funext i
    rcases i with ⟨_|_,_⟩ <;> rfl
  have h := realize_draws stable base sample
  rw [same] at h
  exact ⟨U,_,_,(lift_equal U _ _).mpr (Eventually.mono fix fun _ e => e.1),
    (lift_equal U _ _).mpr (Eventually.mono fix fun _ e => e.2),h,joint_marginals h⟩

end SparseFO
