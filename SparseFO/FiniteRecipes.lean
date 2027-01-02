module
public import SparseFO.ChangeReduct
public import SparseFO.CompilerSearch

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J : Type} {n m : ℕ}
    {D : PoolData L X}

abbrev TagName (L : ℕ → Type) := Bare (PoolLang L) Unit

def TableSupply (D : PoolData L X) (p : TagName L) (u : I → TagName L)
    (g : Bare (PoolLang L) (I ⊕ Unit)) :=
  ∀ o x, InsideTag (D o) p x → ∃ v, (∀ i, InsideTag (D o) (u i) (v i)) ∧ RuleGraph (D o) g v x

inductive Recipe (D : PoolData L X) (R : TagName L → Prop) : TagName L → Prop where
  | real : Recipe D R (GroundTag L)
  | many {k t : ℕ} {p l : TagName L} (g : Bare (PoolLang L) (Fin k ⊕ Unit)) :
      R l → 0 < t → 2*t ≤ k+1 → TableSupply D p (fun _ => l) g →
      (∀ o, Recovered t (RuleGraph (D o) g)) → Recipe D R p
  | pair {s : ℕ} {p l r : TagName L} (a b : Bare (PoolLang L) TwoRoles)
      (q : Bare (PoolLang L) TwoRoles) :
      R l → R r → (∀ o x y, Interp (D o) q (AtTwo x y) → InsideTag (D o) l x ∧ InsideTag (D o) r y) →
      (∀ o, PairImage (D o) a b p q) →
      (∀ o, ¬ RectangleOf (fun x y => Interp (D o) q (AtTwo x y)) s) → Recipe D R p

theorem recipe_mono {R S : TagName L → Prop} {p} (h : Recipe D R p) (f : ∀ l, R l → S l) :
    Recipe D S p := by
  cases h with
  | real => exact .real
  | many g e a b c d => exact .many g (f _ e) a b c d
  | pair a b q e g z h t => exact .pair a b q (f _ e) (f _ g) z h t

def HasRecipe (D : PoolData L X) : ℕ → TagName L → Prop
  | 0,p => PoolTags D p ∧ p = GroundTag L
  | n+1,p => PoolTags D p ∧ Recipe D (HasRecipe D n) p

def ConstructedTag (D : PoolData L X) (p : TagName L) := ∃ n, HasRecipe D n p

theorem recipe_step {p} (h : HasRecipe D n p) : HasRecipe D (n+1) p := by
  induction n generalizing p with
  | zero =>
    rw [HasRecipe] at h
    obtain ⟨b,rfl⟩ := h
    exact ⟨b,.real⟩
  | succ n ih =>
    rw [HasRecipe] at h
    exact ⟨h.1,recipe_mono h.2 (fun _ => ih)⟩

theorem recipe_later {p} (h : HasRecipe D n p) (le : n ≤ m) : HasRecipe D m p := by
  induction m,le using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact recipe_step ih

theorem built_tag {p} (h : HasRecipe D n p) : PoolTags D p := by
  cases n <;> exact h.1

variable [∀ k, Countable (L k)] (A : ∀ o, StructureOn L (X o)) (j : ℕ → PoolJob)

theorem recipe_formation (fair : FairPool j) :
    SortFormation (PoolTheory (WholePool A j)) (ConstructedTag (WholePool A j)) := by
  let F := WholePool A j
  have f := pool_formation A j fair
  constructor
  · rintro k t l d r ⟨n,e⟩ pos sz typed eq recov
    obtain ⟨p,g,a,h⟩ := f.list l d r (built_tag e) pos sz typed eq recov
    have u (o) := h _ _ (theory_contains F o)
    refine ⟨p,g,⟨n+1,a,.many g e pos sz ?_ ?_⟩,h⟩
    · intro o x b
      obtain ⟨v,g⟩ := (u o).onto x b
      exact ⟨_,typed _ _ (theory_contains F o) v ((u o).typed v x g).1,g⟩
    intro o s hs v w x y b c same
    exact ((u o).kernel _ _ _ _ b c).mpr (recov _ _ (theory_contains F o) s hs _ _
      ((u o).typed _ _ b).1 ((u o).typed _ _ c).1 same)
  rintro l r q ⟨n,e⟩ ⟨m,t⟩ ⟨s,b⟩ typed
  obtain ⟨p,x,y,a,h⟩ := f.pair l r q (built_tag e) (built_tag t) ⟨s,b⟩ typed
  exact ⟨p,x,y,⟨max n m + 1,a,.pair x y q (recipe_later e (le_max_left _ _))
    (recipe_later t (le_max_right _ _)) (fun o => typed _ _ (theory_contains F o))
    (fun o => h _ _ (theory_contains F o))
    (fun o => b _ _ (theory_contains F o))⟩,h⟩

end
end SparseFO
