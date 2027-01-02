module
public import SparseFO.BallRuns

@[expose] public section
open Finset Function
open scoped Classical
namespace SparseFO

variable {X I : Type} {E : X → X → Prop} {x y : X} {r : ℕ}

/-- Paths with both ends specified. Only interior vertices must lie in P. -/
def InteriorPath (E : X → X → Prop) (r : ℕ) (P : X → Prop) (x y : X) :=
  ∃ a b, E x a ∧ Within E P a r b ∧ E b y

theorem interior_mono {P Q : X → Prop} (w : InteriorPath E r P x y)
    (sub : ∀ z, P z → Q z) : InteriorPath E r Q x y := by
  obtain ⟨a,b,e,p,t⟩ := w
  exact ⟨a,b,e,within_mono p sub,t⟩

def BlocksAll (E : X → X → Prop) (r : ℕ) (x y : X) (S : Finset X) :=
  ¬ InteriorPath E r (· ∉ S) x y

theorem missed_track (S : Finset X) (h : ¬ BlocksAll E r x y S) :
    ∃ C : Finset X, ∀ T, BlocksAll E r x y T → ∃ w ∈ C, w ∈ T ∧ w ∉ S := by
  obtain ⟨a,b,e,p,t⟩ := Classical.byContradiction h
  obtain ⟨C,_,out,q⟩ := path_support p
  refine ⟨C,fun T hit => ?_⟩
  by_contra no
  exact hit ⟨a,b,e,within_mono q (fun z hz g => no ⟨z,hz,g,out z hz⟩),t⟩

/-- Follow a single missed path at each node. The leaves account for all
vertices essential to any blocker within the remaining size allowance. -/
theorem cut_tree (E : X → X → Prop) (r : ℕ) (x y : X) (d : ℕ) (S : Finset X) :
    ∃ C : Finset X, ∀ T : Finset X, S ⊆ T → T.card ≤ S.card + d →
      BlocksAll E r x y T → ∀ z ∈ T, ¬ BlocksAll E r x y (T.erase z) → z ∈ C := by
  induction d generalizing S with
  | zero =>
    refine ⟨S,fun T sub le _ z hz _ => ?_⟩
    rwa [eq_of_subset_of_card_le sub (by omega)]
  | succ d ih =>
    by_cases b : BlocksAll E r x y S
    · refine ⟨S,fun T sub _ _ z _ free => ?_⟩
      by_contra out
      apply free
      exact fun p => b (interior_mono p (fun w h g =>
        h (mem_erase.mpr ⟨fun eq => out (eq ▸ g),sub g⟩)))
    obtain ⟨C,h⟩ := missed_track S b
    choose W hw using fun w => ih (insert w S)
    refine ⟨C.biUnion W,fun T sub le hit z hz free => ?_⟩
    obtain ⟨w,hwc,hwt,new⟩ := h T hit
    exact mem_biUnion.mpr ⟨w,hwc,hw w T (insert_subset hwt sub)
      (by rw [card_insert_of_notMem new]; omega) hit z hz free⟩

def EssentialCut (E : X → X → Prop) (r : ℕ) (x y : X) (I : Type) (z : X) :=
  ∃ t : I → X, (¬ InteriorPath E r (fun w => ∀ i, w ≠ t i) x y) ∧
    InteriorPath E r (fun w => w = z ∨ ∀ i, w ≠ t i) x y

theorem cut_finite (E : X → X → Prop) (r : ℕ) (x y : X) (I : Type) [Fintype I] :
    ∃ C : Finset X, ∀ z, EssentialCut E r x y I z → z ∈ C := by
  obtain ⟨C,h⟩ := cut_tree E r x y (Fintype.card I) ∅
  refine ⟨C,?_⟩
  rintro z ⟨t,block,walk⟩
  let T := univ.image t
  have hit : BlocksAll E r x y T := fun p => block (interior_mono p
    (fun w out i eq => out (eq.symm ▸ mem_image_of_mem t (mem_univ i))))
  have free : ¬ BlocksAll E r x y (T.erase z) := by
    intro bad
    apply bad (interior_mono walk ?_)
    intro w hw g
    obtain ⟨ne,inT⟩ := mem_erase.mp g
    obtain ⟨i,_,e⟩ := mem_image.mp inT
    exact hw.elim ne (fun a => a i e.symm)
  have mem : z ∈ T := by
    by_contra out
    rw [erase_eq_of_notMem out] at free
    exact free hit
  exact h T (empty_subset _) (by simpa [T] using (card_image_le (s := univ) (f := t)))
    hit z mem free

theorem essential_subset {F : Finset X} (hit : BlocksAll E r x y F) :
    ∃ T : Finset X, BlocksAll E r x y T ∧ ∀ z ∈ T, EssentialCut E r x y (↥T) z := by
  obtain ⟨T,ht,minimal⟩ := exists_min_image (F.powerset.filter (BlocksAll E r x y)) card
    ⟨F,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hit⟩⟩
  obtain ⟨sub,b⟩ := mem_filter.mp ht
  refine ⟨T,b,fun z hz => ⟨Subtype.val,?_,?_⟩⟩
  · exact fun p => b (interior_mono p fun w h g => h ⟨w,g⟩ rfl)
  have free : ¬ BlocksAll E r x y (T.erase z) := fun e =>
    (card_erase_lt_of_mem hz).not_ge (minimal _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp sub)),e⟩))
  apply interior_mono (Classical.byContradiction free)
  intro w out
  by_cases eq : w = z
  · exact Or.inl eq
  exact Or.inr fun i e => out (mem_erase.mpr ⟨eq,e.symm ▸ i.property⟩)

end SparseFO
