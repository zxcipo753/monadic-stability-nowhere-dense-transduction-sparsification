module
public import SparseFO.RecursiveHosts

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} {T U V X Y Z P : Type} {n : ℕ}

theorem lifted_copies (e : Fin n ≃ Y) (G : Facts U Unit Empty Y) (f : Z → Y) (u : Injective f) :
    JustCopies (fun M : P → Finset Z => indexedMarks e (markedHost G f M)) := by
  rintro (j|j) i
  · exact .inl ⟨indexedMarks e G j i,fun _ => Bool.eq_iff_iff.mpr (by
      unfold indexedMarks; rw [decide_eq_true_eq,decide_eq_true_eq]; rfl)⟩
  have hit (M : P → Finset Z) :
      indexedMarks e (markedHost G f M) (.inr j) i = true ↔ ∃ x ∈ M j, f x = e i := by
    rw [indexedMarks,decide_eq_true_eq]
    exact Iff.rfl
  by_cases h : ∃ x, f x = e i
  · obtain ⟨x,w⟩ := h
    refine .inr ⟨j,x,fun M => (hit M).trans ?_⟩
    rw [← w]
    simp [u.eq_iff]
  exact .inl ⟨false,fun M => Bool.eq_false_iff.mpr fun b =>
    h (by obtain ⟨x,_,t⟩ := (hit M).mp b; exact ⟨x,t⟩)⟩

theorem twice_marks (G : Facts U Unit Empty V) (e : Z ≃ Option X)
    (p : X → Y) (a : Option Y → V) (M : P → Finset Z) :
    markedHost G a (stepMarks p (pushMarks e M)) =
      markedHost G (a ∘ Option.map p ∘ e) M := by
  unfold markedHost
  congr 1
  funext j y
  cases j with
  | inl => rfl
  | inr j =>
    apply propext
    change (∃ x ∈ stepMarks p (pushMarks e M) j, a x = y) ↔ ∃ x ∈ M j, a (Option.map p (e x)) = y
    simp [stepMarks,pushMarks]
    constructor
    · rintro ⟨z,m,t⟩; exact ⟨e.symm z,m,by simpa⟩
    rintro ⟨x,m,t⟩; exact ⟨e x,by simpa,t⟩

def ReadsThrough (D : StructureOn L Z) (G : Facts U Unit Empty V) (z : Z → V)
    (f : RealFO L P Empty) (q : GraphQuestion (U ⊕ P) 0) :=
  Injective z ∧ ∀ M, Sat (markedHost G z M) q Fin.elim0 ↔ RealSat D f M Empty.elim

theorem twice_decoded (R : GraphReader L T) (S : GraphReader (StepSymbol L T) U)
    (f : RealFO L P Empty) :
    ∃ q : GraphQuestion (U ⊕ P) 0,
    ∀ {Z X Y V : Type} (D : StructureOn L Z) (e : Z ≃ Option X) (H : Facts T Unit Empty Y)
      (p : X → Y) (G : Facts U Unit Empty V) (a : Option Y → V),
      CorrectGraph H R (prefixReduct (pushModel e D)) p →
      CorrectGraph G S (stepModel (pushModel e D) H p) a →
      ReadsThrough D G (a ∘ Option.map p ∘ e) f q := by
  obtain ⟨q,t⟩ := decoded_sentence S (stepFormula R f)
  refine ⟨q,?_⟩
  intro Z X Y V D e H p G a old new
  refine ⟨new.1.comp ((step_inj old.1).comp e.injective),fun M => ?_⟩
  rw [← twice_marks,t new,step_sentence _ _ _ R old,push_empty]

end
end SparseFO
