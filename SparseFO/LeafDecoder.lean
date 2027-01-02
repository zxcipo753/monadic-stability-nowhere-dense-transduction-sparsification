module
public import SparseFO.LeafHosts

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO

def LeafDomain : FO 2 1 1 1 := .mark 0 0

def LeafDecoder : FO 2 1 1 2 :=
  .ex (.ex (.conj (.atom ![2,1]) (.conj (.atom ![3,0]) (.atom ![1,0]))))

def LeafMarks (d : ℕ) : Marks 1 1 (WordHost d) :=
  fun z _ => Sum.elim (fun _ => false) (fun _ => true) z.2

variable {d : ℕ}

def LeafOutput (d : ℕ) := {x // Holds (BinaryGraph (LeafEdge d WordEdge))
    (LeafMarks d) LeafDomain (fun _ => x)}

def AsLeaf (x : WordTwins d) : LeafOutput d := ⟨(0,.inr x),rfl⟩

theorem as_leaf_bijective (d : ℕ) : Bijective (@AsLeaf d) := by
  constructor
  · intro x y h
    exact Sum.inr.inj (congrArg (fun z : LeafOutput d => z.val.2) h)
  rintro ⟨⟨i,(x|x)⟩,h⟩
  · exact False.elim (Bool.false_ne_true h)
  exact ⟨x,Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)⟩

theorem leaf_read (x y : WordTwins d) :
    Test (BinaryGraph (LeafEdge d WordEdge)) (LeafMarks d) LeafDecoder
      (AsLeaf x).val (AsLeaf y).val ↔ TwinEdge x y := by
  change (∃ a b : Fin 1 × WordHost d,
    LeafEdge d WordEdge (.inr x) a.2 ∧ LeafEdge d WordEdge (.inr y) b.2 ∧
    LeafEdge d WordEdge a.2 b.2) ↔ _
  constructor
  · rintro ⟨a,b,h,g,t⟩
    rw [leaf_unique h,leaf_unique g] at t
    exact t
  exact fun h => ⟨(0,.inl x.2),(0,.inl y.2),rfl,rfl,h⟩

abbrev WordClass : Family 2 := TwinGraphs (B := WordVertex) fun _ => WordEdge

theorem word_member (h : 3 ≤ d) : WordClass (WordTwins d) (BinaryGraph TwinEdge) :=
  ⟨d,h,Equiv.refl _,rfl⟩

theorem direct_read {X : Type} {R : Rel 2 X} (h : WordClass X R) :
    ∃ (Y : Type) (_ : Finite Y) (G : Y → Y → Prop), DirectHosts Y G ∧ Simple G ∧
      ∃ (m : Marks 1 1 Y) (e : X ≃ {z // Holds (BinaryGraph G) m LeafDomain (fun _ => z)}),
        ∀ a : Fin 2 → X,
          Test (BinaryGraph G) m LeafDecoder (e (a 0)).val (e (a 1)).val ↔ R a := by
  obtain ⟨d,hd,e,rfl⟩ := h
  exact ⟨WordHost d,inferInstance,LeafEdge d WordEdge,⟨d,hd,Equiv.refl _,fun _ _ => Iff.rfl⟩,
    leaf_simple (word_simple d) d,LeafMarks d,
    e.trans (Equiv.ofBijective AsLeaf (as_leaf_bijective d)),fun a => leaf_read _ _⟩

def WordAdjacent {X : Type} (R : Rel 2 X) (x y : X) := R ![x,y]

theorem class_height {X : Type} {R : Rel 2 X} (h : WordClass X R) :
    Finite X ∧ Simple (WordAdjacent R) ∧ Ladder (WordAdjacent R) 2 ∧ ¬ Ladder (WordAdjacent R) 3 := by
  obtain ⟨d,hd,e,rfl⟩ := h
  obtain ⟨s,⟨a,b,t⟩,n⟩ := exact_height hd
  refine ⟨Finite.of_injective e e.injective,⟨fun x => s.1 (e x),fun x y => s.2 (e x) (e y)⟩,
    ⟨e.symm ∘ a,e.symm ∘ b,?_⟩,fun ⟨x,y,g⟩ => n ⟨e ∘ x,e ∘ y,g⟩⟩
  intro i j
  change TwinEdge (e (e.symm (a i))) (e (e.symm (b j))) ↔ _
  rw [e.apply_symm_apply,e.apply_symm_apply]
  exact t _ _

end SparseFO
