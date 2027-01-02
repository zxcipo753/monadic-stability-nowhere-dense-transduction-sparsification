module
public import SparseFO.SplitTransfer

@[expose] public section
open Function Set
open scoped Classical
namespace SparseFO
variable {L : ℕ → Type} {X I W : Type} {D : StructureOn L X} {M A B : Set X}
  {q : (I → W) → X}

theorem rule_partition (el : ElementaryBase D M) (h : SetFS D M B A)
    (real : ∀ w, Splittable D M (q fun _ => w)) (cover : ∀ x, ∃ a, ByRule D q a x) :
    ∃ B' A', B ⊆ B' ∧ A ⊆ A' ∧ SetFS D M B' A' ∧ B' ∪ A' = univ ∧ B' ∩ A' = M := by
  obtain ⟨U,V,b,a,g⟩ := maximal_sides h
  refine ⟨U,V,b,a,g.fs,eq_univ_of_forall ?_,common_base el g⟩
  intro x
  obtain ⟨r,hr⟩ := cover x
  exact rules_split el g real hr

theorem split_transfer (el : ElementaryBase D M) (real : ∀ w, Splittable D M (q fun _ => w))
    {x : X} {r : SortRule L} (hr : ByRule D q r x) : Splittable D M x := by
  intro J K _ _ b a e
  have h : SetFS D M (range b) (range a) := by
    intro V Z _ _ v z hv hz
    choose f hf using (show ∀ i, ∃ j, b j = v i from hv)
    choose g hg using (show ∀ i, ∃ j, a j = z i from hz)
    rw [show v = b ∘ f from funext fun i => (hf i).symm,
      show z = a ∘ g from funext fun i => (hg i).symm]
    exact fs_restrict e
  obtain ⟨U,V,bu,av,m⟩ := maximal_sides h
  have hb : InBase U b := fun i => bu ⟨i,rfl⟩
  have ha : InBase V a := fun i => av ⟨i,rfl⟩
  rcases rules_split el m real hr with l|l
  · left
    apply m.fs _ _ _ _ _ ha
    rintro (_|i); exact l; exact hb i
  right
  apply m.fs _ _ _ _ hb
  rintro (_|i); exact l; exact ha i

end SparseFO
