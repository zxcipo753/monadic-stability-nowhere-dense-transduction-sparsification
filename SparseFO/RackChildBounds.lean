module
public import SparseFO.RackStepFrame

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} [ShelfKeys L] {I A U B X : Type} [DecidableEq I]
    [Fintype I] [Encodable I] [Fintype A] [Encodable A] [DecidableEq B] [Fintype B]
    [Encodable B] {F : Description L I A U B} (d : DescriptionWiring F) (h : WiredBounds L)
variable [Fintype U] [Encodable U]

def richPrices : WiredBounds (StepSymbol L (LocalPalette F)) :=
  let _ := extensionKeys L (LocalPalette F)
  let _ := shelf_fibers (StepSymbol L (LocalPalette F))
  paletteBounds (K := stepClass F h) (fun P _ _ => stepFrame d h P) (step_low h)

theorem rich_prices : Controls (stepClass F h) (richPrices d h) := by
  let _ := extensionKeys L (LocalPalette F)
  let _ := shelf_fibers (StepSymbol L (LocalPalette F))
  exact palette_bounds (fun P _ _ => stepFrame d h P) (step_low h) (fun _ _ m _ => m)

def stepPrices : WiredBounds (StepSymbol L (LocalPalette F)) :=
  fun P _ _ f w => richPrices d h P f w +
    (Fintype.card (PortLabels B)*(Fintype.card I+1)+2)

theorem step_prices [Finite X] (D : StructureOn L (Option X)) (m : NumericalTheory h _ D)
    (ok : Nontrivial X → Interp (prefixReduct D) (SortCheck F) Empty.elim)
    {P : Type} [Fintype P] [Encodable P] {f : RealFO (StepSymbol L (LocalPalette F)) P Bool}
    (w : Wiring f) (M : P → Finset (Option (Vertex B (QNode F.book (prefixReduct D))))) :
    ¬ Ladder (ReadEdge (stepStructure F D) f M) (stepPrices d h P f w + 1) := by
  intro l
  rcases subsingleton_or_nontrivial X with small|large
  · let R := ReadEdge (stepStructure F D) f M
    apply tiny_step_bound F (prefixReduct D) (R := fun a b => R (a 0) (b 0))
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    obtain ⟨a,b,t⟩ := truncate_ladder (show
      Fintype.card (PortLabels B)*(Fintype.card I+1)+2 ≤ stepPrices d h P f w+1 by
      unfold stepPrices; omega) l
    exact ⟨fun i _ => a i,fun j _ => b j,t⟩
  let _ := finite_host F (prefixReduct D)
  exact rich_prices d h P f w _ _ ⟨X,large,D,m,ok large,rfl⟩ M
    (truncate_ladder (by unfold stepPrices; omega) l)

variable {K : Structures L} {S : ℕ → SchemeData L} {j : ℕ} [z : SchemeWiring (WithEmpty S j)]

theorem child_bounds (fin : ∀ X D, K X D → Finite X) (b : Controls K h) :
    Controls (afterTag S K j) (stepPrices z.data (piecePrices h)) := by
  rintro P _ _ f w Y _ E ⟨X,_,D,m,t,e⟩
  cases e
  exact step_prices z.data (piecePrices h) D
    (numerical_memory _ (piece_prices h b fin) m inferInstance) (selected_sort t) w

end SparseFO
