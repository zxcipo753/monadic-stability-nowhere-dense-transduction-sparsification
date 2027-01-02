module
public import SparseFO.ShelfCascade
public import SparseFO.SharesSearch
public import SparseFO.PrefixVisitBound

@[expose] public section
open Function Finset
namespace SparseFO


variable {L : ℕ → Type} {T U : Type} {w m b : ℕ}
    [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    [Encodable (Σ n, L n)] [ReadableKey (Σ n, L n)] [Fintype (L 0)] [Encodable (L 0)]
    (R : GraphReader L T) (S : GraphReader (StepSymbol L T) U)
    (a : Fits L w) (f : U ⊕ Empty ≃ Fin b)

def ShelfExecution (c : SymbolIndex L) (s : InputTape m) (x : Fin m) (i : ℕ)
    {X : Type} (e : Fin m ≃ Option X) (cost : ℕ) :=
  let D := tapeModel c s x
  let A := UniversalSchedule a i
  let Q := guardQuestion (originalLayout L) R S a
  let F := rowFeed A R S (originalLayout L)
  let h := rowAddress a f i
  FirstPass (UniversalSchedule a) D i ∧
  (∀ j ≤ i, FrontTrace R S a (originalLayout L) j) ∧
  ∃ (Y W : Type) (_ : Finite Y) (_ : Finite W)
    (H : Facts T Unit Empty Y) (p : X → Y) (G : Facts U Unit Empty W) (y : Option Y → W),
    CorrectGraph H R (prefixReduct (pushModel e D)) p ∧
    CorrectGraph G S (stepModel (pushModel e D) H p) y ∧
    ∃ (r : RowBank A m) (d t l : ℕ),
      SharesSearch G (y ∘ Option.map p ∘ e) Q f (guardFront R S a (originalLayout L)) F h i r d t ∧
      RowLedger A c s x r i l ∧ cost = t + d + l

theorem shelf_execution (c : SymbolIndex L) (s : InputTape m) (x : Fin m) (i : ℕ)
    {X : Type} (e : Fin m ≃ Option X) {A B : ℝ} (h : ShelfCascade R S a f c s x e i A B) :
    ∃ t, ShelfExecution R S a f c s x i e t ∧
      (t:ℝ) ≤ A+A + queryCount (UniversalSchedule a i) c s x i * B := by
  obtain ⟨Y,W,fY,fW,H,p,G,y,old,new,g₁,g₂⟩ := h
  obtain ⟨first,trace,finish⟩ := g₁
  obtain ⟨d,l,r,install,ledger,bd,bl⟩ := g₂
  obtain ⟨t,both,bt⟩ := shares_search _ _ _ _ _ _ _ _ _ _ install finish
  refine ⟨t+d+l,⟨first,trace,Y,W,fY,fW,H,p,G,y,old,new,r,d,t,l,both,ledger,rfl⟩,?_⟩
  rw [Nat.cast_add,Nat.cast_add]
  exact add_le_add (add_le_add bt bd) bl

end SparseFO
