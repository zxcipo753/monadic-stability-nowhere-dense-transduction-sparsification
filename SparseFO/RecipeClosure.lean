module
public import SparseFO.FiniteRecipes

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J : Type} {n m : ℕ}
    {D : PoolData L X}

abbrev Shelf (D : PoolData L X) := Finset (Subtype (ConstructedTag D))
abbrev BuiltPanel (D : PoolData L X) := Panel (PoolTheory D) (ConstructedTag D)

def RecipeLevel (x : Subtype (ConstructedTag D)) := Nat.find x.property

def EarlierTag (S : Shelf D) (x : Subtype (ConstructedTag D)) (p : TagName L) :=
  ∃ y ∈ S, y.val = p ∧ RecipeLevel y < RecipeLevel x

def CompleteShelf (S : Shelf D) := ∀ x ∈ S, Recipe D (EarlierTag S x) x.val

theorem shelf_union {S T : Shelf D} (g : CompleteShelf S) (h : CompleteShelf T) :
    CompleteShelf (S ∪ T) := by
  intro x e
  rcases mem_union.mp e with e|e
  · exact recipe_mono (g _ e) fun _ ⟨y,t,l⟩ => ⟨y,mem_union_left _ t,l⟩
  exact recipe_mono (h _ e) fun _ ⟨y,t,l⟩ => ⟨y,mem_union_right _ t,l⟩

theorem shelf_for (x : Subtype (ConstructedTag D)) : ∃ S : Shelf D, x ∈ S ∧ CompleteShelf S := by
  have step (x : Subtype (ConstructedTag D)) :
      Recipe D (fun p => ∃ y : Subtype (ConstructedTag D), y.val = p ∧
        RecipeLevel y < RecipeLevel x) x.val := by
    have a : HasRecipe D (RecipeLevel x) x.val := Nat.find_spec x.property
    cases h : RecipeLevel x with
    | zero =>
      rw [h,HasRecipe] at a
      rw [a.2]
      exact .real
    | succ n =>
      rw [h,HasRecipe] at a
      exact recipe_mono a.2 fun p e => ⟨⟨p,n,e⟩,rfl,Nat.lt_succ_of_le (Nat.find_min' _ e)⟩
  generalize he : RecipeLevel x = m
  induction m using Nat.strong_induction_on generalizing x with
  | h m ih =>
    have prep : ∃ S : Shelf D, CompleteShelf S ∧ Recipe D (EarlierTag S x) x.val := by
      generalize hz : x.val = p
      have e := step x
      rw [hz] at e
      cases e with
      | real => exact ⟨∅,by simp [CompleteShelf],.real⟩
      | many g h pos sz onto recov =>
        obtain ⟨y,rfl,lt⟩ := h
        obtain ⟨S,hy,h⟩ := ih _ (lt.trans_eq he) y rfl
        exact ⟨S,h,.many g ⟨_,hy,rfl,lt⟩ pos sz onto recov⟩
      | pair a b q f g ty law ban =>
        obtain ⟨y,rfl,lt⟩ := f
        obtain ⟨z,rfl,le⟩ := g
        obtain ⟨S,hy,h⟩ := ih _ (lt.trans_eq he) y rfl
        obtain ⟨T,hz,t⟩ := ih _ (le.trans_eq he) z rfl
        exact ⟨_,shelf_union h t,.pair a b q ⟨_,mem_union_left _ hy,rfl,lt⟩
          ⟨_,mem_union_right _ hz,rfl,le⟩ ty law ban⟩
    obtain ⟨S,a,b⟩ := prep
    refine ⟨insert x S,mem_insert_self _ _,?_⟩
    intro y hy
    have e : Recipe D (EarlierTag S y) y.val := by
      rcases mem_insert.mp hy with rfl|g
      · exact b
      exact a _ g
    exact recipe_mono e fun _ ⟨z,t,l⟩ => ⟨z,mem_insert_of_mem t,l⟩

theorem shelf_extend (S : Shelf D) : ∃ T : Shelf D, S ⊆ T ∧ CompleteShelf T := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp [CompleteShelf]⟩
  | @insert x S _ ih =>
    obtain ⟨T,g,t⟩ := ih
    obtain ⟨U,h,u⟩ := shelf_for x
    exact ⟨_,insert_subset (mem_union_right _ h) (g.trans subset_union_left),shelf_union t u⟩

end
end SparseFO
