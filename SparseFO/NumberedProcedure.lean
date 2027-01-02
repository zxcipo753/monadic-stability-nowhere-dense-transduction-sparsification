module
public import SparseFO.SparsificationTheorem

@[expose] public section
open Function Finset
namespace SparseFO

open Encodable
variable {L : ℕ → Type} [ShelfKeys L] {K : Structures L} {X : Type} {m k : ℕ}

/-- Natural number interface for closed sentences, with no order or
finite type arguments for the binders of the decoded sentence. -/
def sentenceCode {p : Bare L Empty} (w : Wiring p) := encode (packTest w id id)

theorem sentence_code {p : Bare L Empty} (w : Wiring p) (D : StructureOn L X) :
    Interp D (TestNumber L Empty Empty (sentenceCode w)) Empty.elim ↔ Interp D p Empty.elim := by
  unfold Interp TestNumber sentenceCode
  rw [from_number,pack_test,comp_id,comp_id]

theorem every_sentence (p : Bare L Empty) :
    ∃ j, ∀ (X : Type) (D : StructureOn L X),
      Interp D (TestNumber L Empty Empty j) Empty.elim ↔ Interp D p Empty.elim :=
  ⟨_,fun _ D => sentence_code (sentenceWires p) D⟩

variable (a : Fits L (k+1)) (b : ℕ → ℕ)

def decideNumber (j : ℕ) (D : InputFamily L m) :=
  decideInput a (wireNumber (P := Empty) (V := Empty) j) D

def sentenceCost (j q d : ℕ) :=
  timeConstant b a (wireNumber (P := Empty) (V := Empty) j) q d

theorem decide_number (j : ℕ) (D : InputFamily L m) :
    decideNumber a j D = true ↔ Interp (inputFamily D) (TestNumber L Empty Empty j) Empty.elim :=
  decide_input a _ D

/-- Pull the decoder and the sentence test back to the original names.
The dense bound uses a symbol witnessing the actual arity. -/
theorem numbered_sparsification (fin : ∀ X D, K X D → Finite X) (low : HalfStable K)
    (valid : ValidLadders K b) (D : StructureOn L X) (mem : K X D) (e : X ≃ Fin m)
    (A : InputFamily L m) (eq : inputFamily A = pushModel e D) :
    let r := encodeInput a A
    returnedGraphs a (Relabelled K) _ (r.2.graph.binary ()) ∧
    (∃ h : r.1 < selectedCut b a + 2,
      let i : Fin (selectedCut b a + 2) := ⟨r.1,h⟩
      CorrectGraph (FlagHost (S := fun j : Fin (selectedCut b a + 2) =>
        rackTags a j) i r.2.graph r.2.marker) (compiledReader b a) D (r.2.point ∘ e)) ∧
    ∀ [PagePlan] (q d : ℕ),
      (∃ t, rackProgram k L a m A r t ∧
        ∀ _ : L (k+2), (wordVisits q m t:ℝ) ≤ encoderConstant b a q d *
          ((denseEntries L m:ℝ)+2)^(1+1/((k:ℝ)+2)+tolerance d)) ∧
      ∀ j, (decideNumber a j A = true ↔ Interp D (TestNumber L Empty Empty j) Empty.elim) ∧
        ∃ t, EvaluationRun a (wireNumber (P := Empty) (V := Empty) j) A (decideNumber a j A) t ∧
          (wordVisits q m t:ℝ) ≤ sentenceCost a b j q d*((m:ℝ)+2)^((k:ℝ)+3+tolerance d) := by
  intro r
  have g := numbered_family D mem e A eq
  have u := renamed_valid valid
  obtain ⟨h,t⟩ := returned_reader a b u A g
  rw [eq] at t
  refine ⟨⟨m,A,g,Equiv.refl _,fun _ _ => Iff.rfl⟩,⟨h,decode_numbering t⟩,?_⟩
  intro π q d
  have cert := (theorem_A a fin low).2.2.2.2.2 b valid
  obtain ⟨_,_,v⟩ := cert.2.2 m A g
  obtain ⟨_,⟨l,run,_,_,dense⟩,decision⟩ := v q d _ le_rfl
  refine ⟨⟨l,run,fun sym => dense _ (dense_actual sym m)⟩,?_⟩
  intro j
  have z := (decision _ (wireNumber (P := Empty) (V := Empty) j)).2.2
  refine ⟨?_,z⟩
  rw [decide_number,eq,interp_numbering]

end SparseFO
