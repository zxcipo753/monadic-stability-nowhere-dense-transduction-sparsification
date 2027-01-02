module
public import SparseFO.RackNumerical
public import SparseFO.RackTranslation

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} [ShelfKeys L] {K : Structures L} (h : WiredBounds L)
    {X : Type} {D : StructureOn L X}

theorem numerical_memory (ok : Controls K h) [Finite X] (mem : K X D) (ne : Nonempty X) :
    NumericalTheory h X D := by
  refine ⟨ne,?_⟩
  intro i
  unfold PrintedQuestions numericalReply
  generalize FromNumber QueryData i _ = z
  let q := PrintedQuery L z
  let N := wiredSlot h z.1 z.2.1 + 1
  rw [forbid_ladder]
  intro v m _ g
  apply ok (Fin z.1) (.subst id toBoolArgs (TestNumber L (Fin z.1) _ z.2.1))
    (.subst (wireNumber z.2.1)) X D mem m
  have t (i j : Fin N) :
      EndPair (v (.inr (.inl i))) (v (.inr (.inr j))) ∘ toBoolArgs =
        v ∘ RowSlots q i j := by funext k; rcases k with k|k <;> rfl
  refine ⟨fun i => v (.inr (.inl i)),fun j => v (.inr (.inr j)),fun i j => ?_⟩
  exact (iff_of_eq (congrArg (RealSat D q.test m) (t i j))).trans (g i j)

def numericalFrame : GroundFamily (NumericalTheory h) where
  laws := generatedRules (shelfIndex L)
  reply := numericalReply h
  goal := WiredSentence (shelfIndex L)
  exactModel := by
    intro p w
    let c := shelfIndex L
    constructor
    · rintro ⟨Y,H,t⟩
      exact ⟨Y,DecodedModel c H,⟨⟨H.point⟩,fun i => (wired_sentence c H (wireForbid i _)).mp
        (t (i+1) _ rfl)⟩,(wired_sentence c H w).mp (t 0 _ rfl)⟩
    rintro ⟨Y,E,⟨⟨y⟩,m⟩,u⟩
    let H := NumberedModel c E y
    have e : DecodedModel c H = E := numbered_model c E y
    refine ⟨Y,H,?_⟩
    rintro (_|i) z eq
    · cases eq
      exact (wired_sentence c H w).mpr (by rw [e]; exact u)
    cases eq
    exact (wired_sentence c H (wireForbid i _)).mpr (by rw [e]; exact m i)

end SparseFO
