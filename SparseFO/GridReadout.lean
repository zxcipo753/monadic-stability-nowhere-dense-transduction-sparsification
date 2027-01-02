module
public import SparseFO.GridFormula
public import SparseFO.IndependentColumns

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {I J C X : Type} {O : X → X → Prop} {F : X → X → C} {k : ℕ}

def ApartStrips (O : X → X → Prop) (s : I → Set X) :=
  ∀ i j, i ≠ j → (∀ x ∈ s i, ∀ y ∈ s j, O x y) ∨ (∀ y ∈ s j, ∀ x ∈ s i, O y x)

def StripBounds (O : X → X → Prop) (s : I → Set X) (u : J → Bool → X) (p : I → J) :=
  ∀ i x, x ∈ s i → ∀ j, (O (u j false) x ∧ O x (u j true)) ↔ p i = j

theorem orient_witness (h : StrictLine O) {S : Set X} (x y : ↥S)
    {i : I} (b : I → X) (e : ∀ j, F x.val (b j) ≠ F y.val (b j) ↔ i = j) :
    ∃ a c : ↥S, O a.val c.val ∧ ∀ j, F a.val (b j) ≠ F c.val (b j) ↔ i = j := by
  have ne : x.val ≠ y.val := fun t => (e i).mpr rfl (congrArg (F · (b i)) t)
  rcases h.2.2 _ _ ne with l|l
  · exact ⟨x,y,l,e⟩
  exact ⟨y,x,l,fun j => ne_comm.trans (e j)⟩

theorem paired_rows [Fintype I] {s : I → Set X} (h : StrictLine O) (t : ApartStrips O s)
    (x y : ∀ i, ↥(s i)) (p : ∀ i, O (x i).val (y i).val) (i j : I) :
    Consecutive O (univ.image fun a => (y a).val) (x i).val (y j).val ↔ i = j := by
  have asymm {a b} (g : O a b) (f : O b a) := h.1 a (h.2.1 _ _ _ g f)
  constructor
  · rintro ⟨a,b⟩
    by_contra ne
    rcases t i j ne with l|l
    · exact b ⟨_,mem_image_of_mem _ (mem_univ i),p i,l _ (y i).property _ (y j).property⟩
    exact asymm a (l _ (y j).property _ (x i).property)
  rintro rfl
  refine ⟨p i,?_⟩
  rintro ⟨z,m,g,u⟩
  obtain ⟨j,_,rfl⟩ := mem_image.mp m
  by_cases e : i = j
  · subst j; exact h.1 _ u
  rcases t i j e with l|l
  · exact asymm u (l _ (y i).property _ (y j).property)
  exact asymm g (l _ (y j).property _ (x i).property)

theorem read_grid [Fintype I] [Fintype J] [Fintype C] [Nonempty C]
    (h : StrictLine O) (u : I → Bool → X) (v : J → Bool → X)
    (s : I × J → Set X) (t : J → Set X) (p : ApartStrips O s)
    (a : StripBounds O s u Prod.fst) (d : StripBounds O t v id)
    (many : ∀ i, ManyColumns F (s i) (t i.2) k)
    (big : RuleCount (I × J) C < k) (q : I → J → Prop) :
    ∃ M : Fin 3 → Finset X, ∀ i j, ReadsCell O F M (u i) (v j) ↔ q i j := by
  obtain ⟨b,w⟩ := select_columns (I := I × J) (k := k) (C := C) F s (fun i => t i.2)
    (fun i => many i) big
  let z := fun i : I × J => (b i).val
  have choices (i : I × J) : ∃ x y : ↥(s i), O x.val y.val ∧
      ∀ j, F x.val (z j) ≠ F y.val (z j) ↔ i = j := by
    obtain ⟨x,y,e⟩ := w i
    exact orient_witness h x y (F := F) (i := i) z e
  choose x y r g using choices
  let A := univ.image fun i => (x i).val
  let B := univ.image fun i => (y i).val
  let S := (univ.filter fun i : I × J => q i.1 i.2).image z
  let M : Fin 3 → Finset X := ![A,B,S]
  refine ⟨M,fun i j => ?_⟩
  constructor
  · rintro ⟨_,m,_,n,_,l,c,o,o',u',v',e⟩
    obtain ⟨i₁,_,rfl⟩ := mem_image.mp (show _ ∈ A from m)
    obtain ⟨i₂,_,rfl⟩ := mem_image.mp (show _ ∈ B from n)
    obtain ⟨i₃,t₃,rfl⟩ := mem_image.mp (show _ ∈ S from l)
    have pair := (paired_rows h p x y r i₁ i₂).mp c
    subst i₂
    have matchEq := (g i₁ i₃).mp e
    subst i₃
    have l := (a _ _ (x i₁).property i).mp ⟨o,o'⟩
    have l' : i₁.2 = j := (d _ _ (b i₁).property j).mp ⟨u',v'⟩
    rw [← l,← l']
    exact (mem_filter.mp t₃).2
  intro e
  let ij := (i,j)
  obtain ⟨f,f'⟩ := (a ij _ (x ij).property i).mpr rfl
  obtain ⟨l,l'⟩ := (d j _ (b ij).property j).mpr rfl
  exact ⟨_,mem_image_of_mem (fun k => (x k).val) (mem_univ ij),
    _,mem_image_of_mem (fun k => (y k).val) (mem_univ ij),
    _,mem_image_of_mem z (mem_filter.mpr ⟨mem_univ ij,e⟩),
    (paired_rows h p x y r ij ij).mpr rfl,f,f',l,l',(g _ _).mpr rfl⟩

end
end SparseFO
