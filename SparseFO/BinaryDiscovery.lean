module
public import SparseFO.BinaryWindows

@[expose] public section
open Function Finset
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} {w : ℕ} {K : Structures L}
    [Fintype (PositiveSymbols L)] [∀ n, Countable (L n)]
    [Encodable (Σ n, L n)] [Encodable (PositiveSymbols L)] [Finite (L 0)]
    (a : Fits L w) (b : ∀ n, L n → n ≤ 2) (fin : ∀ X D, K X D → Finite X)
    (low : HalfStable K) (G : SchemeData L) [SchemeWiring G] (c : SymbolIndex L)

abbrev WindowRunner (G : SchemeData L) (n : ℕ) :=
  (WindowLabels G.tags G.slots → Finset (Fin n)) → Bool × ℕ

def ReadsRows {n : ℕ} (u : WindowRunner G n) (h : G.slots → Finset (Fin n))
    (W : RowTests (rowTotal G n)) (p : Fin (rowTotal G n) → Bool) (B : ℝ) :=
  let t := windowRun (fun i j => u (windowMarks i j h)) (probeHeight (rowTotal G n)) 0
  t.1 = (discoverRows W p).1 ∧ (t.2:ℝ) ≤ (discoverRows W p).2*B

include a b fin low in
theorem point_discovery {ε : ℝ} (pos : 0 < ε) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ n (s : InputTape n) (x : Fin n), PiecesOf K _ (tapeModel c s x) →
    ∀ (X : Type) [Finite X], (Fin n ≃ Option X) →
      ∃ (v : ℕ) (run : WindowRunner G n), FromTables _ _ v run ∧
        (v:ℝ) ≤ A*(1+Nat.card X:ℝ)^(2+ε) ∧
        ReadsRows G run (fun _ => ∅) (rowTests G c s x) (fun _ => true)
          (B*(1+Nat.card X:ℝ)^(1+ε)) := by
  obtain ⟨A,B,r,t,h⟩ := binary_windows a b fin low (pointWindow G) pos
  refine ⟨A,B,r,t,?_⟩
  intro n s x mem X _ e
  obtain ⟨v,u,m,z,g⟩ := h _ _ e _ mem
  exact ⟨v,u,m,z,g _ _ _ _ (point_window G c s x)⟩

include a b fin low in
/-- One installation for the fixed label and source tag. Changing
the source representative and both endpoints changes only marks. -/
theorem link_discovery (d : G.labels) (j : G.tags) {ε : ℝ} (pos : 0 < ε) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ n (s : InputTape n) (x : Fin n), PiecesOf K _ (tapeModel c s x) →
    ∀ (X : Type) [Finite X], (Fin n ≃ Option X) →
      ∃ (v : ℕ) (run : WindowRunner G n), FromTables _ _ v run ∧
        (v:ℝ) ≤ A*(1+Nat.card X:ℝ)^(2+ε) ∧
        ∀ i : KeptRow (rowTests G c s x), (rowsRadix G n i).1 = j →
        ReadsRows G run (fun a => {(rowsRadix G n i).2 a}) (rowTests G c s x)
          (tapeNeighbor G c s x d i) (B*(1+Nat.card X:ℝ)^(1+ε)) := by
  obtain ⟨A,B,r,t,h⟩ := binary_windows a b fin low (linkWindow G d j) pos
  refine ⟨A,B,r,t,?_⟩
  intro n s x mem X _ e
  obtain ⟨v,u,m,z,g⟩ := h _ _ e _ mem
  refine ⟨v,u,m,z,?_⟩
  rintro i rfl
  exact g _ _ _ _ (link_window G c s x d i)

end
end SparseFO
