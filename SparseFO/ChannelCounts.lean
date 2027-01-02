module
public import SparseFO.RowAnswers

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
theorem count_replies {I : Type} [Fintype I] (f : I → ℕ) {B : ℝ}
    (d : ∀ i, (f i:ℝ) ≤ B) :
    ((∑ i, f i : ℕ):ℝ) ≤ Fintype.card I * B := by
  rw [Nat.cast_sum]
  exact (sum_le_sum (s := univ) (fun i _ => d i)).trans (by simp)

theorem count_transcripts {I : Type} [Fintype I] (f g : I → ℕ) {B : ℝ}
    (d : ∀ i, (f i:ℝ) ≤ g i * B) :
    ((∑ i, f i : ℕ):ℝ) ≤ (∑ i, g i : ℕ) * B := by
  rw [Nat.cast_sum,Nat.cast_sum,sum_mul]
  exact sum_le_sum fun i _ => d i

variable {L : ℕ → Type} (G : SchemeData L) [SchemeWiring G] {m : ℕ}
    (c : SymbolIndex L) (s : InputTape m) (x : Fin m)

variable [Fintype (L 0)] {r : RowBank G m} {B : ℝ}
    (t : Responds (tapeModel c s x) (rowQuestions G) r B)

def rowVisits (u : RowBank G m) :=
  let I := KeptRow (rowTests G c s x)
  (runDirectory G u).2 + (∑ z, ∑ i : I, (runInk G u z i).2) +
    (∑ z, (runNull G x u z).2) + ∑ b, ∑ i : I, (runLinks G u b i).2

include t in
theorem row_visits :
    let links := ∑ b, linkCalls (tapeNeighbor G c s x) b
    (rowVisits G c s x r:ℝ) ≤
      ((tapeDirectory G c s x).2 + dataCount G * keptCount G c s x +
        Fintype.card (L 0) + links : ℕ) * B := by
  have h (z) := count_replies (fun i : KeptRow (rowTests G c s x) => (runInk G r z i).2)
    (fun i => (routed_ink G c s x t z i).2)
  have u := count_replies _ h
  have l (b) := count_transcripts
    (fun i : KeptRow (rowTests G c s x) => (runLinks G r b i).2)
    (fun i => (tapeLinks G c s x b i).2) (fun i => (routed_links G c s x t b i).2)
  have y := count_transcripts _ _ l
  have z := count_replies (fun i => (runNull G x r i).2) (fun i => (routed_null G c s x t i).2)
  simp only [rowVisits,Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc]
  exact add_le_add (add_le_add (add_le_add (routed_directory G c s x t).2 u) z) y

end
end SparseFO
