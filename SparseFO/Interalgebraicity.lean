module
public import SparseFO.Algebraic

@[expose] public section
open Filter Function
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {X Y J : Type} {D : StructureOn L X} {M : Set X} {E : StructureOn L Y}
  {K : Structures L} {v : Bool → X} {a b : X}

/-- Only finite successions of elementary ultrapowers are used. -/
inductive Enlargement (D : StructureOn L X) : {Y : Type} → StructureOn L Y → Prop where
  | self : Enlargement D D
  | step {Y T : Type} {E : StructureOn L Y} [Nonempty Y] :
    Enlargement D E → (U : Ultrafilter T) → Enlargement D (PowerModel E U)

theorem enlarge_trans {W : Type} {F : StructureOn L W} (h : Enlargement D E)
    (g : Enlargement E F) : Enlargement D F := by
  induction g with
  | self => exact h
  | step _ u ih => exact .step ih u

def ComponentTheory (D : StructureOn L X) :=
  ∀ {Y : Type} {E : StructureOn L Y}, Enlargement D E →
    StableTests E ∧ ∀ Z, ElementaryBase E Z → Splits E Z

theorem real_theory (low : SingletonBounds K) (mem : K X D) : ComponentTheory D := by
  intro Y E ext
  have each : ∃ A, SingletonBounds A ∧ A Y E := by
    induction ext with
    | self => exact ⟨K,low,mem⟩
    | @step V T F _ _ u ih =>
      obtain ⟨A,h,t⟩ := ih
      exact ⟨Powers A,power_bounds h,V,T,inferInstance,F,u,t,HEq.rfl,rfl⟩
  obtain ⟨A,h,t⟩ := each
  exact ⟨stable_real h t,fun _ => real_splits h t⟩

/-- Semantic form of the allowed presentation hypotheses in full models.
The vocabulary for the real reduct can differ from the full vocabulary. -/
def ChartModels (D : StructureOn L X) :=
  ∀ {Y : Type} {E : StructureOn L Y}, Enlargement D E →
    ∀ Z, ElementaryBase E Z →
    ∃ (T : ℕ → Type) (W : Type) (_ : Nonempty W) (A : Structures T) (G : StructureOn T W)
      (B : Set W) (C : Chart G B Y), SingletonBounds A ∧ A W G ∧ ElementaryBase G B ∧
      Nonempty (InterpretedBase E Z C)

theorem chart_theory (h : ChartModels D) : ComponentTheory D := by
  intro Y E ext
  constructor
  · intro I _ J _ R hr
    have el : ElementaryBase E Set.univ := by
      rintro _ _ _ _ ⟨w,t⟩
      exact ⟨w,fun _ => trivial,t⟩
    obtain ⟨_,_,_,_,_,_,C,low,mem,_,⟨d⟩⟩ := h ext _ el
    let f : (Σ _ : I ⊕ J, C.slot) → (Σ _ : I, C.slot) ⊕ (Σ _ : J, C.slot) :=
      fun z => Sum.elim (fun i => .inl ⟨i,z.2⟩) (fun j => .inr ⟨j,z.2⟩) z.1
    exact image_height low mem (C := TupleChart (fun _ : I => C))
      (E := TupleChart (fun _ : J => C)) (over_pre (d.pull hr) f)
  intro Z el
  obtain ⟨_,_,_,_,_,_,_,low,mem,base,⟨d⟩⟩ := h ext Z el
  exact interpreted_splits d low mem base

theorem no_two_bases (models : ComponentTheory D) (el : ElementaryBase D M)
    (out : ∀ c, v c ∉ M) {N : Set X} (elem : ElementaryBase D N)
    (sep : SeparateAt D N (v false) (v true))
    (alg : ∀ c, Algebraic D (insert (v (!c)) M) (v c)) : False := by
  let _ : Nonempty X := ⟨v false⟩
  obtain ⟨P,t⟩ := traces_exist el v
  have split := (models .self).2 N elem
  have law {T : Type} (u : Ultrafilter T) :=
    (models (.step .self u)).2 _ (power_base u elem)
  have diffuse (z) : ¬ Mean P (fun w => w false = z) :=
    point_diffuse (out false) (marginal t (fun _ => false)) z
  have data (c : Bool) :
      ∃ (J : Type) (_ : Finite J) (z : J → X) (R : (Bool → X) → (J → X) → Prop) (d : ℕ),
      BinaryOver D ∅ R ∧ Limited R c d ∧ Mean P (fun u => R u z) := by
    obtain ⟨J,_,z,R,d,hz,h,g,f⟩ := algebraic_guard (alg c)
    exact ⟨J,inferInstance,z,R,d,h,f,(t.2 _ (over_fix
      (larger_base (binary_flip h) (Set.empty_subset M)) id hz)).mp g⟩
  obtain ⟨_,_,_,_,_,hr,fin,yes⟩ := data false
  obtain ⟨c,free⟩ := free_side (v := v) (law P) hr (limited_thin fin) diffuse yes sep.2.2
  obtain ⟨J,_,z,R,d,h,f,hit⟩ := data c
  have diff : v c ∉ N := by cases c; exact sep.1; exact sep.2.1
  have both : ApartAt D N (v c) (v (!c)) := by
    cases c
    · exact sep.2.2
    exact split.sym sep.2.2
  obtain ⟨n,ban⟩ := (models .self).1 _ _ R (over_top h)
  exact ban (fiber_ladders (fun _ => law _) t diff both free h f hit n)

theorem transfer_algebraic [Nonempty X] {T : Type} {u : Ultrafilter T}
    {f : X → PowerSpace u X} {A : Set X} (keep : KeepsDiagram D (PowerModel D u) A f)
    (hv : InBase A v) {c : Bool} [Finite J] {z : J → X} (hz : InBase M z) (sub : M ⊆ A)
    {R : (Bool → X) → (J → X) → Prop} {d : ℕ}
    (hr : BinaryOver D ∅ R) (hit : R v z) (fin : Limited R c d) :
    Algebraic (PowerModel D u) (insert (f (v (!c))) (f '' M)) (f (v c)) := by
  obtain ⟨S,hs,g⟩ := power_compare u hr
  rw [Set.image_empty] at hs
  have yes : S (f ∘ v) (f ∘ z) := by
    have diag (w : Bool ⊕ J → X) :=
      (g (fun _ => w ∘ Sum.inl) (fun _ => w ∘ Sum.inr)).trans (mean_const _ _)
    exact (diagram_lift keep hs diag (Sum.elim v z)
      (by rintro (i|j); exact hv i; exact sub (hz j))).mpr hit
  let a := f (v (!c))
  let B := insert a (f '' M)
  let e : Unit ⊕ J → PowerSpace u X := WithOne (f ∘ z) a
  let σ : Bool ⊕ J → (Unit ⊕ J) ⊕ Unit := Sum.elim
    (fun k => if k = c then .inr () else .inl (.inl ())) (fun j => .inl (.inr j))
  have he : InBase B e := by
    rintro (_|j)
    · exact Set.mem_insert _ _
    exact Or.inr ⟨_,hz j,rfl⟩
  let F := fun w : Unit → PowerSpace u X => S (MixAt c (w ()) a) (f ∘ z)
  have hf : Over (PowerModel D u) B F := by
    apply over_congr (over_fix (larger_base hs (Set.empty_subset B)) σ he)
    intro w
    have eq : (Sum.elim e w ∘ σ) ∘ Sum.inl = MixAt c (w ()) a :=
      by funext i; cases i <;> cases c <;> rfl
    rw [eq]
    exact Iff.rfl
  obtain ⟨s,h⟩ := limited_thin (lift_limited g fin) a (f ∘ z)
  refine ⟨F,hf,?_,s,fun y hy => ?_⟩
  · have eq : MixAt c (f (v c)) a = f ∘ v := by
      unfold a
      funext i; cases c <;> cases i <;> rfl
    unfold F Point
    rwa [eq]
  simpa [MixAt] using h (MixAt c y a) (by cases c <;> rfl) hy

theorem interalgebraicity [∀ n, Countable (L n)] (models : ComponentTheory D)
    (el : ElementaryBase D M) (out : ∀ c, v c ∉ M)
    (alg : ∀ c, Algebraic D (insert (v (!c)) M) (v c)) :
    ¬ FreeIn K D (v false) (v true) := by
  intro fr
  let _ : Nonempty X := ⟨v false⟩
  choose J fj z R d hz hr hit fin using fun c => algebraic_guard (alg c)
  let _ : ∀ c, Finite (J c) := fj
  let S := ⋃ c, Set.range (z c)
  have small : S.Countable := Set.countable_iUnion fun c => Set.countable_range (z c)
  have sub : S ⊆ M := by
    intro x hx
    obtain ⟨c,j,rfl⟩ := Set.mem_iUnion.mp hx
    exact hz c j
  obtain ⟨B,hB,bm,bc,be⟩ := inner_hull D S small el sub
  let A := B ∪ Set.range v
  have hv : InBase A v := fun i => Or.inr ⟨_,rfl⟩
  have ba : B ⊆ A := fun _ g => Or.inl g
  obtain ⟨u,f,N,_,keep,inj,_,_,_,_,_,elem,sep⟩ :=
    free_extension (bc.union (Set.countable_range v)) (hv false) (hv true) fr
  have outside (c) : f (v c) ∉ f '' B := by
    rintro ⟨w,hw,e⟩
    exact out c ((inj (ba hw) (hv c) e) ▸ bm hw)
  have law : ComponentTheory (PowerModel D u) :=
    fun h => models (enlarge_trans (.step .self u) h)
  exact no_two_bases (v := f ∘ v) law (diagram_base keep be ba) outside elem sep
    (fun c => transfer_algebraic keep hv (z := z c)
      (fun i => hB (Set.mem_iUnion.mpr ⟨c,i,rfl⟩)) ba (hr c) (hit c) (fin c))

end SparseFO
