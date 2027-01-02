module
public import SparseFO.FirstChild
public import SparseFO.SuccessorInput
public import SparseFO.ArityVisits

@[expose] public section
open Function Finset
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} [Fintype (L 0)] [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    {k m : ℕ} (c : SymbolIndex L)

variable {K : Structures L} (a : Fits L (k+2)) (cut : ℕ)
    (plan : VisitScheme (StepSymbol L (outputNames (UniversalSchedule a) cut)) k)

def LinkedInputs (R : InputFamily L (m+1)) (b : ℕ) :=
  let S := UniversalSchedule a
  ∃ (v u : Fin (m+1) → ℕ) (j : Fin (m+1) → Fin (cut+2)),
    prefixRows c a R v ∧
    (∀ i, DecodedAt S cut (prefixReduct (extensionData R i)) (j i) ∧
      visitTree plan (childInput S R i (j i)) (u i)) ∧
    (j 0 = 0 ∧ ∃ e : Option (Vertex (S 0).labels Empty) ≃ Fin (childCard S R 0 (j 0)),
      inputFamily (childInput S R 0 (j 0)) = pushModel e
        (stepModel (extensionData R 0) (starterGraph S R cut) Fin.elim0)) ∧
    (∀ i : Fin m, TransferRows c R i S (sentIndex c a R i) (sentPrefix c R i) cut
      (v i.castSucc) (j i.succ)) ∧ b = denseEntries L (m+1) + ∑ i, (v i+u i)

theorem linked_inputs (R : InputFamily L (m+1)) (b : ℕ)
    (v : visitTree (.extend c a cut plan) R b) : LinkedInputs c a cut plan R b := by
  rw [visitTree] at v
  obtain ⟨p,q,j,g,t,e⟩ := v
  exact ⟨p,q,j,g,t,first_child _ R _ (t 0).1,fun i =>
    successor_input c a R i g (j i.succ) (t i.succ).1,e⟩

theorem linked_bound (u : RunsWithin (.extend c a cut plan) K) {ε : ℝ} (d : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m (R : InputFamily L (m+1)), K _ (inputFamily R) →
      ∃ b, LinkedInputs c a cut plan R b ∧ (b:ℝ) ≤ C*((m:ℝ)+3)^((k:ℝ)+4+ε) := by
  obtain ⟨C,p,h⟩ := u ε d
  refine ⟨C,p,?_⟩
  intro m R mem
  obtain ⟨b,v,w⟩ := h _ R mem
  refine ⟨b,linked_inputs c a cut plan R b v,?_⟩
  push_cast at w
  rw [show (m:ℝ)+1+2 = m+3 by ring,show (k:ℝ)+1+3 = k+4 by ring] at w
  exact w

end
end SparseFO
