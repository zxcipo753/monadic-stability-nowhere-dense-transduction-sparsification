module
public import SparseFO.CoreComparison

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

abbrev TaggedTest (P : Type) (c : ℕ) := Fin c → Fin c → HostTest P
structure FiberReader (P : Type) (c : ℕ) where
  edge : TaggedTest P c
  owner : TaggedTest P c
  compare : TaggedTest P c

variable {X Y P Z : Type} {c n w h l : ℕ} {K : GraphOrderClass}
  {F : X → X → Prop} {E O : Y → Y → Prop} {G : BaseFamily}
  {R : FiberReader P c}

def ReadTags (f : TaggedTest P c) (E O : Y → Y → Prop) (M : P → Finset Y)
    (x y : Fin c × Y) := HostEval (f x.1 y.1) E O M x.2 y.2

structure FiberData (R : FiberReader P c) (F : X → X → Prop)
    (E O : Y → Y → Prop) (n : ℕ) where
  marks : P → Finset Y
  center : X → Fin c × Y
  row : X → Fin n → Fin c × Y
  col : X → Fin n → Fin c × Y
  inj : Injective center
  edges : ∀ x y, ReadTags R.edge E O marks (center x) (center y) ↔ F x y
  owns : ∀ x y i, ReadTags R.owner E O marks (center x) (row y i) ↔ x = y
  ladder : ∀ x i j, ReadTags R.compare E O marks (row x i) (col x j) ↔ i ≤ j

def LongFibers (K : GraphOrderClass) (G : BaseFamily) (R : FiberReader P c) :=
  ∀ (X : Type) [Finite X] (F : X → X → Prop), G X F → Simple F → ∀ n,
    ∃ Y E O, K Y E O ∧ Nonempty (FiberData R F E O n)

def UniformTests (K : GraphOrderClass) (R : FiberReader P c) (h : ℕ)
    (S : Finset (RowQuery (CoreLang P w))) (l : ℕ) :=
  ∀ i j, HostBound K h (R.compare i j) S l

theorem all_tests_bound [Finite P] (k : OrderedHosts K) (nd : NowhereDense (ForgetOrder K))
    (R : FiberReader P c) (w h : ℕ) :
    ∃ S : Finset (RowQuery (CoreLang P w)), ∃ l, UniformTests K R h S l := by
  choose s a g using fun z : Fin c × Fin c => core_bound h k nd w (R.compare z.1 z.2)
  refine ⟨univ.biUnion s,univ.sup a,?_⟩
  intro i j W _ H U M b m t x y e u
  let z := (i,j)
  have v : a z ≤ univ.sup a := le_sup (f := a) (mem_univ _)
  apply g z W H U M b m t (x ∘ Fin.castLE v) (y ∘ Fin.castLE v)
  · exact fun r l => e _ _
  exact fun _ _ q f => u _ _ q (mem_biUnion.mpr ⟨z,mem_univ _,f⟩)

def FiberSize (c l m : ℕ) := c*c*m*l+1

theorem avoid_keys [Finite Y] {S : Finset (RowQuery (CoreLang P w))}
    (d : FiberData R F E O n) (bound : UniformTests K R h S l)
    (g : K Y E O) {b : Y → Fin (w+1)} (colors : ChainColors O h b)
    (key : Y → Z) (same : ∀ x y, key x = key y →
      Matching (CoreData E O h b d.marks) {x | CoreAt O h x} S x y)
    (x : X) (avoid : Finset (Fin c × Z)) (big : FiberSize c l avoid.card ≤ n) :
    ∃ i, ((d.row x i).1,key (d.row x i).2) ∉ avoid := by
  by_contra! bad
  let tags := fun i => ((d.row x i).1,(d.col x i).1)
  let code := fun i => (tags i,(⟨_,bad i⟩ : ↥avoid))
  obtain ⟨v,hv⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card code
    (by simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,FiberSize,Nat.succ_le_iff]
      using big : Fintype.card ((Fin c × Fin c) × ↥avoid) * l < Fintype.card (Fin n))
  let A := univ.filter fun i => code i = v
  have enough : l ≤ A.card := le_of_lt hv
  let f := (Fin.castLEOrderEmb enough).trans (A.orderEmbOfFin rfl)
  have fixed (i) : code (f i) = v :=
    (mem_filter.mp (A.orderEmbOfFin_mem rfl (Fin.castLE enough i))).2
  have tag (i) : tags (f i) = v.1 := congrArg Prod.fst (fixed i)
  refine bound v.1.1 v.1.2 Y E O d.marks b g colors
    (fun i => (d.row x (f i)).2) (fun i => (d.col x (f i)).2) ?_ ?_
  · intro i j
    have q := d.ladder x (f i) (f j)
    unfold ReadTags at q
    rw [show (d.row x (f i)).1 = v.1.1 from congrArg Prod.fst (tag i),
        show (d.col x (f j)).1 = v.1.2 from congrArg Prod.snd (tag j)] at q
    exact q.trans f.map_rel_iff
  intro i j
  exact same _ _ (congrArg (fun z => z.2.val.2) ((fixed i).trans (fixed j).symm))

theorem choose_distinct_keys [Fintype X] (k : X → Fin n → Z)
    (room : ∀ x (s : Finset Z), s.card ≤ Fintype.card X → ∃ i, k x i ∉ s) :
    ∃ f : X → Fin n, Injective (fun x => k x (f x)) := by
  suffices step : ∀ A : Finset X, ∃ f : X → Fin n, Set.InjOn (fun x => k x (f x)) ↑A by
    obtain ⟨f,m⟩ := step univ
    exact ⟨f,fun x y e => m (mem_univ x) (mem_univ y) e⟩
  intro A
  induction A using Finset.induction_on with
  | empty =>
    exact ⟨fun x => (room x ∅ (by simp)).choose,fun _ m => (notMem_empty _ m).elim⟩
  | @insert x A out ih =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨i,b⟩ := room x (A.image fun y => k y (f y)) (card_image_le.trans (card_le_univ _))
    have ne (y) (m : y ∈ A) : y ≠ x := fun e => out (e ▸ m)
    refine ⟨update f x i,?_⟩
    intro y g z h e
    dsimp only at e
    rcases mem_insert.mp g with rfl|p <;> rcases mem_insert.mp h with rfl|q
    · rfl
    · rw [update_self,update_of_ne (ne z q)] at e
      exact (b (mem_image.mpr ⟨z,q,e.symm⟩)).elim
    · rw [update_self,update_of_ne (ne y p)] at e
      exact (b (mem_image.mpr ⟨y,p,e⟩)).elim
    rw [update_of_ne (ne y p),update_of_ne (ne z q)] at e
    exact hf p q e

end
end SparseFO
