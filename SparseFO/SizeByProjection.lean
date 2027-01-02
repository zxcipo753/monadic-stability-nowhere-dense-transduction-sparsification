module
public import SparseFO.CopyLadders
public import SparseFO.NumberCoverage

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {L T : ℕ → Type} {A J X W : Type} [Finite A]
    {E : StructureOn T X} {D : StructureOn L W}
    {q : (A → W) → X} {r : X → W} (p : SortCodes L T A)

/-- One marked section of the real projection suffices. The graph of the
total quotient map gives disjoint codes on that section, even if most
quotient points have many representatives. -/
def sectionTest : CodeFormula T Unit (EnumSize A) :=
  .conj (.allOf fun i => .mark () (.inr i))
    (.subst Empty.elim (Sum.map id (IndexEnum A)) p.graph)

theorem section_test (h : Presents p D E q r) (S : Finset X) (y : X) (v : Fin (EnumSize A) → X) :
    IsCode E (sectionTest p) (fun _ => S) y v ↔
      (∀ i, v i ∈ S) ∧ y = q (r ∘ v ∘ IndexEnum A) := by
  apply and_congr Iff.rfl
  have e : Sum.elim (Point y) v ∘ Sum.map (id : Unit → Unit) (IndexEnum A) =
      Sum.elim (Point y) (v ∘ IndexEnum A) := by funext i; cases i <;> rfl
  change RealSat E p.graph ((fun _ : Unit => S) ∘ Empty.elim)
    (Sum.elim (Point y) v ∘ Sum.map id (IndexEnum A)) ↔ _
  rw [e,show (fun _ : Unit => S) ∘ (Empty.elim : Empty → Unit) =
    Empty.elim by funext i; exact i.elim]
  exact h.graph y (v ∘ IndexEnum A)

theorem section_disjoint (h : Presents p D E q r)
    (a : W → X) (right : LeftInverse r a) (S B : Finset X) (inc : ∀ w, a w ∈ S) :
    DisjointCodes S B (IsCode E (sectionTest p) (fun _ => S)) := by
  refine ⟨?_,fun y _ v t => ((section_test p h S y v).mp t).1,?_⟩
  · intro y _
    obtain ⟨b,rfl⟩ := h.down.onto y
    refine ⟨a ∘ b ∘ (IndexEnum A).symm,(section_test p h S _ _).mpr ⟨fun _ => inc _,?_⟩⟩
    apply congrArg q
    funext i
    simp [right _]
  intro y _ z _ v u t
  exact ((section_test p h S _ _).mp u).2.trans ((section_test p h S _ _).mp t).2.symm

theorem projection_growth [Finite J] [Nonempty A] [∀ n, Countable (T n)]
    {K : Structures L} (low : SingletonBounds K) (rules : J → SortRule T)
    {ε : ℝ} (eps : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W X : Type) [Finite W] [Finite X] (D : StructureOn L W)
      (E : StructureOn T X) (q : (A → W) → X) (r : X → W),
      K W D → Presents p D E q r → (∀ x, ∃ j, ByRule E q (rules j) x) →
      (Nat.card X : ℝ) ≤ C * (1 + Nat.card W : ℝ)^(1+ε) := by
  have stable : SingletonBounds (GeneratedSorts K p rules) :=
    marked_bounds (fun W _ E mem u _ => sorts_history p rules low W E mem u)
  have pos : 0 < EnumSize A := @Fintype.card_pos A (Fintype.ofFinite A) _
  obtain ⟨C,nn,b⟩ := tuple_code_growth (stable_dependent stable) (sectionTest p) pos eps
  refine ⟨C,nn,?_⟩
  intro W X _ _ D E q r mem h cover
  let _ := Fintype.ofFinite W
  let _ := Fintype.ofFinite X
  have onto : Surjective r := fun w => by
    obtain ⟨v,e⟩ := h.up.onto w
    exact ⟨v (),e⟩
  obtain ⟨a,right⟩ := onto.hasRightInverse
  have codes := section_disjoint p h a right (univ.image a) univ
    (fun w => mem_image_of_mem a (mem_univ w))
  have t := b _ E ⟨W,D,q,r,mem,h,cover⟩ _ _ _ codes
  simpa only [Nat.card_eq_fintype_card,card_image_of_injective _ right.injective,card_univ] using t

end
end SparseFO
