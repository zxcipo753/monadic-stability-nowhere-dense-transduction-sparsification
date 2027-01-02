module
public import SparseFO.TaggedGraph

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO

variable {K : ∀ X : Type, (X → X → Prop) → Prop} {c p : ℕ}

def GraphFamily (K : ∀ X : Type, (X → X → Prop) → Prop) : Family 2 :=
  fun X R => ∃ G, K X G ∧ Simple G ∧ R = TaggedRel G

def ColoredGraphs (K : ∀ X : Type, (X → X → Prop) → Prop) (c p : ℕ) :
    Structures (TagLang c p) := fun X D =>
  ∃ (G : X → X → Prop) (M : Marks c p X), K X G ∧ Simple G ∧ D = TaggedData G M

theorem nowhere_ladder (nd : NowhereDense K) (f : FO 2 c p 2) :
    ∃ n, ∀ (X : Type) (G : X → X → Prop), K X G → Simple G →
      ∀ M, ¬ Ladder (Test (TaggedRel G) M f) n := by
  let s := TagView c p
  let H := ColoredGraphs K c p
  have supp : ∀ X D, H X D → SupportedFacts s D := by
    rintro X _ ⟨G,M,_,simple,rfl⟩
    exact ⟨simple,fun _ _ _ g => Or.inr (Or.inl g)⟩
  have empty : ∀ X D, H X D → SectionSet s D = ∅ := by
    intro X D _
    exact Set.eq_empty_of_forall_notMem fun _ h => h rfl
  have sparse : ∀ r, ∃ k, ∀ X D, H X D → ¬ CliqueMinor (AtPair D s.edge) r k := by
    intro r
    obtain ⟨k,g⟩ := nd r
    refine ⟨k,?_⟩
    rintro X _ ⟨G,M,h,_,rfl⟩
    exact g _ _ h
  choose n ban using fun t => empty_section s H supp empty sparse (TranslateTags f (TagPair t))
  refine ⟨CopyBound n,fun X G k simple M => copy_bound n ?_⟩
  rintro t ⟨a,b,lad⟩
  exact ban t _ _ ⟨G,M,k,simple,rfl⟩ ⟨a,b,fun i j =>
    (translate_pair G M f t (a i) (b j)).trans (lad i j)⟩

theorem nowhere_stable (nd : NowhereDense K) : MonadicallyStable (GraphFamily K) := by
  intro c p _ dom edge all
  obtain ⟨n,ban⟩ := nowhere_ladder nd edge
  obtain ⟨X,_,_,⟨G,k,s,rfl⟩,M,e,h⟩ := all n
  exact ban _ _ k s M ⟨fun i => (e (.inl i)).val,fun j => (e (.inr j)).val,
    fun i j => h (.inl i) (.inr j)⟩

end SparseFO
