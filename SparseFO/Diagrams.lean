module
public import SparseFO.FreePairs

@[expose] public section
open Filter Finset
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {X I : Type} {D : StructureOn L X} {A : Set X}
  {a b : X} {U : Ultrafilter TrialPlace}

abbrev DiagramItem (D : StructureOn L X) (A : Set X) :=
  Σ n, {R : (Fin n → X) → Prop // Over D ∅ R} × (Fin n → ↥A)

def Original (i : DiagramItem D A) := fun j => (i.2.2 j).val
def Retains (i : DiagramItem D A) (g : X → X) :=
  i.2.1.val (g ∘ Original i) ↔ i.2.1.val (Original i)

def Portion (a b : X) (t : Finset (DiagramItem D A)) (x y : X) :=
  ∃ g : X → X, g a = x ∧ g b = y ∧ ∀ i : ↥t, Retains i.val g

theorem plain_eq (D : StructureOn L X) (i j : I) :
    Over D ∅ (fun u : I → X => u i = u j) :=
  ⟨Empty,inferInstance,.eq i j,Empty.elim,fun k => k.elim,fun _ => Iff.rfl⟩

theorem portion_test (a b : X) (t : Finset (DiagramItem D A)) :
    PairTest D ∅ (Portion a b t) := by
  let T := Σ i : ↥t, Fin i.val.1
  let f : T → X := fun z => Original z.1.val z.2
  let s := insert a (insert b (univ.image f))
  let i : ↥s := ⟨a,by simp [s]⟩
  let j : ↥s := ⟨b,by simp [s]⟩
  let atS (z : T) : ↥s := ⟨f z,mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem f
    (mem_univ z)))⟩
  let F (v : ↥s ⊕ TwoRoles → X) := ∀ k : ↥t,
    k.val.2.1.val (fun l => v (.inl (atS ⟨k,l⟩))) ↔ k.val.2.1.val (Original k.val)
  have h : Over D ∅ F := over_all (fun k : ↥t => over_iff_const
    (over_pre k.val.2.1.property (fun l => Sum.inl (atS ⟨k,l⟩))) _)
  have q := over_ex (over_and (plain_eq D (.inl i) (.inr (.inl ())))
    (over_and (plain_eq D (.inl j) (.inr (.inr ()))) h))
  apply over_congr q
  intro u
  constructor
  · rintro ⟨v,g,k,r⟩
    let e := fun x => if hx : x ∈ s then v ⟨x,hx⟩ else x
    have same (z : ↥s) : e z.val = v z := by simp [e,z.property]
    refine ⟨e,(same i).trans g,(same j).trans k,fun l => ?_⟩
    have eq : e ∘ Original l.val = fun p => v (atS ⟨l,p⟩) :=
      funext fun p => same (atS ⟨l,p⟩)
    unfold Retains
    rw [eq]
    exact r l
  rintro ⟨g,h,k,r⟩
  exact ⟨fun z => g z.val,h,k,r⟩

theorem stage_large (law : IndexLaw U) (n : ℕ) : Mean U (fun w => n < w.stage.2) := by
  have h := law.order (fun i : Fin (n+1) => Early i.val)
    (fun _ _ lt => Sum.Lex.inl_lt_inl_iff.mpr lt)
  apply Eventually.mono h
  intro w t
  change n + 1 ≤ w.stage.2
  simpa using Fintype.card_le_of_injective _ t.injective

abbrev StageGrid (X : Type) := ∀ s : TrialStage, Fin s.2 → Fin s.2 → X → X
abbrev Column (X : Type) := ∀ s : TrialStage, Fin s.2 → X

def AtLate (g : StageGrid X) (w : TrialPlace) :=
  g w.stage (w.pos (Late 0)) (w.pos (Late 1))

theorem diagram_matrices [∀ n, Countable (L n)] (count : A.Countable)
    (fr : FreeHere D a b) (law : IndexLaw U) :
    ∃ (l r : Column X) (g : StageGrid X),
      (∀ s, Function.Injective (l s)) ∧ (∀ s, Function.Injective (r s)) ∧
      (∀ s i j, g s i j a = l s i ∧ g s i j b = r s j) ∧
      ∀ z : DiagramItem D A, Mean U (fun w => Retains z (AtLate g w)) := by
  let _ : Nonempty X := ⟨a⟩
  let _ : Countable ↥A := count
  let _ : ∀ n, Countable {R : (Fin n → X) → Prop // Over D ∅ R} :=
    fun _ => countable_over D ∅ Set.countable_empty
  obtain ⟨c,inj⟩ := Countable.exists_injective_nat (DiagramItem D A)
  have fin (n : ℕ) : {z | c z < n}.Finite :=
    by
      have h := (Finset.range n).finite_toSet.preimage inj.injOn
      exact h.subset (fun _ hx => Finset.mem_range.mpr hx)
  let t := fun n => (fin n).toFinset
  have each (s : TrialStage) := fr _ (portion_test a b (t s.2))
    ⟨id,rfl,rfl,fun _ => Iff.rfl⟩ s.2
  unfold RectangleOf Portion at each
  choose l r hl hr all using each
  choose g hg using all
  refine ⟨l,r,g,hl,hr,fun s i j => ⟨(hg s i j).1,(hg s i j).2.1⟩,fun z => ?_⟩
  exact Eventually.mono (stage_large law (c z)) fun w h =>
    (hg w.stage _ _).2.2 ⟨z,(fin _).mem_toFinset.mpr h⟩


def KeepsDiagram (D : StructureOn L X) {Y : Type} (E : StructureOn L Y) (A : Set X) (f : X → Y) :=
  ∀ (I P : Type) [Finite I] [Finite P] (p : RealFO L P I) (v : I → X), InBase A v →
    (RealSat D p (fun _ => ∅) v ↔ RealSat E p (fun _ => ∅) (f ∘ v))

def NewCopy (U : Ultrafilter TrialPlace) (g : StageGrid X) (x : X) :=
  LiftPoint U (fun w => AtLate g w x)

theorem keep_tests [Nonempty X] {g : StageGrid X}
    (h : ∀ z : DiagramItem D A, Mean U (fun w => Retains z (AtLate g w))) :
    KeepsDiagram D (PowerModel D U) A (NewCopy U g) := by
  intro I P _ _ p v hv
  let _ := Fintype.ofFinite I
  let e := Fintype.equivFin I
  let R := fun u => RealSat D p (fun _ => ∅) (u ∘ e)
  have hr : Over D ∅ R := ⟨P,inferInstance,.subst id e p,fun _ => ∅,by simp,fun _ => Iff.rfl⟩
  let z : DiagramItem D A := ⟨_,⟨R,hr⟩,fun i => ⟨v (e.symm i),hv _⟩⟩
  have eq : Original z ∘ e = v := by funext i; simp [Original,z]
  have hit : Mean U fun w =>
      RealSat D p (fun _ => ∅) v ↔ RealSat D p (fun _ => ∅) (AtLate g w ∘ v) := by
    apply Eventually.mono (h z)
    intro w t
    change RealSat D p _ ((AtLate g w ∘ Original z) ∘ e) ↔ RealSat D p _ (Original z ∘ e) at t
    rw [Function.comp_assoc,eq] at t
    exact t.symm
  exact ((mean_const U _).symm.trans (eventually_congr hit)).trans
    (power_truth (D := D) U p (fun _ => ∅) (fun _ _ => ∅)
      (fun _ _ => by simp [mean_const]) (fun w => AtLate g w ∘ v)).symm

theorem keep_pair {Y : Type} {E : StructureOn L Y} {f : X → Y}
    (h : KeepsDiagram D E A f) (ha : a ∈ A) (hb : b ∈ A) : SamePair D a b E (f a) (f b) := by
  have q : InBase A (AtTwo a b) := by rintro (_|_); exact ha; exact hb
  have eq : f ∘ AtTwo a b = AtTwo (f a) (f b) := by funext i; cases i <;> rfl
  intro P _ p
  exact (h _ _ p _ q).trans (by rw [eq]; rfl)

theorem keep_injective {Y : Type} {E : StructureOn L Y} {f : X → Y}
    (h : KeepsDiagram D E A f) : Set.InjOn f A := by
  intro x hx y hy g
  exact (keep_pair h hx hy Empty (.eq (.inl ()) (.inr ()))).mpr g

abbrev ConstantFamily (X : Type) := fun _ : TrialStage => X

def PointTable (l : Column X) : RowTable (ConstantFamily X) Unit := fun s i _ => l s i

theorem column_outside (law : IndexLaw U) (l : Column X) (inj : ∀ s, Function.Injective (l s))
    (m : ℕ) : Chosen U (PointTable l) (Late m) () ∉ Past (ConstantFamily X) U := by
  rintro ⟨n,f,h⟩
  have t : Mean U (fun w => f w.stage (History n w) = l w.stage (w.pos (Late m))) :=
    (lift_equal U _ _).mp h
  have step : Early n < Early (n+1) := Sum.Lex.inl_lt_inl_iff.mpr (Nat.lt_succ_self _)
  have e := (shift_pair law (n := n) (fun j _ => Sum.Lex.inl_lt_inr j m)
    (show Late m < Late (m+1) from Sum.Lex.inr_lt_inr_iff.mpr (Nat.lt_succ_self m))
    (fun _ lt => Sum.Lex.inl_lt_inl_iff.mpr lt) step
    (fun s v i _ => f s v = l s i)).mp t
  obtain ⟨w,u,v,k⟩ := (Eventually.and t (Eventually.and e
    (ordered_indices law (show Early n < Late m from Sum.Lex.inl_lt_inr _ _)))).exists
  exact k.ne (inj w.stage (v.symm.trans u))



variable {K : Structures L} [∀ n, Countable (L n)]

/-- S and N are elementary substructures of the same power, so N is
elementary in S. The map preserves the entire diagram on A. -/
theorem free_extension (count : A.Countable) (_ha : a ∈ A) (_hb : b ∈ A)
    (fr : FreeIn K D a b) :
    ∃ (U : Ultrafilter TrialPlace) (f : X → PowerSpace U X) (N S : Set (PowerSpace U X)),
      KeepsDiagram D (PowerModel D U) A f ∧ Set.InjOn f A ∧ f '' A ⊆ S ∧
      S.Countable ∧ ElementaryBase (PowerModel D U) S ∧ N ⊆ S ∧ N.Countable ∧
      ElementaryBase (PowerModel D U) N ∧ SeparateAt (PowerModel D U) N (f a) (f b) := by
  let _ : Nonempty X := ⟨a⟩
  obtain ⟨U,law⟩ := index_limit Unit Blocks
  obtain ⟨l,r,g,li,ri,edge,hit⟩ := diagram_matrices count (free_local fr) law
  let f := NewCopy U g
  let E := PowerModel D U
  let B := Past (ConstantFamily X) U
  let l' := PointTable l
  let r' := PointTable r
  let start := fun j => Chosen U l' (Early j) ()
  let _ : ∀ s, Nonempty (ConstantFamily X s) := fun _ => ⟨a⟩
  let _ : Nonempty (PowerSpace U X) := ⟨f a⟩
  have el : ElementaryBase E B := past_elementary (W := ConstantFamily X) (fun _ => D) U
  have sub : Set.range start ⊆ B := by
    rintro _ ⟨j,rfl⟩
    exact ⟨j+1,fun s v => l s (v (Fin.last j)),rfl⟩
  obtain ⟨N,early,inside,c,elem⟩ := inner_hull E _ (Set.countable_range start) el sub
  obtain ⟨S,all,small,se⟩ := small_hull E _ ((count.image f).union c)
  have kept := keep_tests hit
  refine ⟨U,f,N,S,kept,keep_injective kept,fun _ h => all (Or.inl h),small,se,
    fun _ h => all (Or.inr h),c,elem,?_⟩
  have left : f a = Chosen U l' (Late 0) () :=
    (lift_equal U _ _).mpr (Eventually.of_forall (fun _ => (edge _ _ _).1))
  have right : f b = Chosen U r' (Late 1) () :=
    (lift_equal U _ _).mpr (Eventually.of_forall (fun _ => (edge _ _ _).2))
  rw [left,right]
  exact ⟨fun h => column_outside law l li 0 (inside h),
    fun h => column_outside law r ri 1 (inside h),
    late_subbase law (fun _ => D) l' r' elem inside (fun j _ => early ⟨j,rfl⟩)⟩

theorem countable_extension [Countable X] (fr : FreeIn K D a b) :
    ∃ (U : Ultrafilter TrialPlace) (f : X → PowerSpace U X) (N S : Set (PowerSpace U X)),
      KeepsDiagram D (PowerModel D U) Set.univ f ∧ Function.Injective f ∧ Set.range f ⊆ S ∧
      S.Countable ∧ ElementaryBase (PowerModel D U) S ∧ N ⊆ S ∧ N.Countable ∧
      ElementaryBase (PowerModel D U) N ∧ SeparateAt (PowerModel D U) N (f a) (f b) := by
  obtain ⟨u,f,n,s,h,i,t,all⟩ := free_extension Set.countable_univ trivial trivial fr
  exact ⟨u,f,n,s,h,fun _ _ e => i trivial trivial e,by simpa using t,all⟩

theorem free_pair_iff (mem : K X D) : FreeIn K D a b ↔
    ∃ (Y : Type) (E : StructureOn L Y) (N : Set Y) (x y : Y),
      SamePair D a b E x y ∧ ElementaryBase E N ∧ SeparateAt E N x y := by
  constructor
  · intro fr
    have c : ({a,b} : Set X).Countable := (Set.countable_singleton b).insert a
    obtain ⟨u,f,n,s,h,_,_,_,_,_,_,el,sep⟩ := free_extension c (by simp) (by simp) fr
    exact ⟨_,_,n,f a,f b,keep_pair h (by simp) (by simp),el,sep⟩
  rintro ⟨_,_,_,_,_,h,_,sep⟩
  exact separate_free mem h sep


end SparseFO
