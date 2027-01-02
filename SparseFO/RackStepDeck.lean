module
public import SparseFO.RackSlices

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} {I A U B X V T P : Type} [DecidableEq I] [Fintype I]
    [Fintype A] [Encodable A] [DecidableEq B] {F : Description L I A U B}
    {D : StructureOn L X} (c : SymbolIndex L) (d : DescriptionWiring F) (H : CountModel X)

def stepDeck : CodeDeck (StepSymbol L (LocalPalette F)) (StepTag B I) A where
  domain i := rWire (oldSymbols c) (wireDom d.book i.2)
  equal := stepSame (oldSymbols c) d
  test
    | .old,t => rBool (t 0).1.isSome
    | .color r,t => fun f => stepColor (oldSymbols c) d (t 0).1 (t 0).2 r (f ∘ Prod.mk 0)
    | .edge,t => stepEdge (oldSymbols c) d t
    | .cut r J _,t => sliceCheck F c r J t

abbrev stepStructure (F : Description L I A U B) (D : StructureOn L (Option X)) :=
  numericStep D (BuiltHost F (prefixReduct D)) (LocalPoint F (prefixReduct D))

theorem step_deck : GoodDeck H (stepDeck c d) (stepRep F (prefixReduct (shaped c H)))
    (stepStructure F (shaped c H)) where
  onto := by let _ : Nonempty X := ⟨H.point⟩; exact step_onto
  domain i := by rw [← shape_old]; exact tag_domain (oldSymbols c) d H i
  equal t := by rw [← shape_old]; exact step_same (oldSymbols c) d H t
  test := by
    intro n r t
    cases r with
    | cut r J p => exact slice_check c H F r J p _ _
    | old =>
      intro f u v h
      obtain ⟨y,_,e⟩ := h 0
      change CodeSat H (rBool _ f) u ↔ (v 0).isSome = true
      rw [r_bool,← e,stepPort,Option.isSome_map]
    | color r =>
      intro f u v h
      obtain ⟨y,g,e⟩ := h 0
      change _ ↔ ∃ w, v 0 = some w ∧ (BuiltHost F (prefixReduct (shaped c H))).unary r w
      rw [← e]
      have l := step_color (oldSymbols c) d H (t 0).2 (f ∘ Prod.mk 0) u
      rw [shape_old] at l
      exact l y g (t 0).1 r
    | edge =>
      intro f u v h
      obtain ⟨y,p,e⟩ := chart_nodes h
      change _ ↔ ∃ a b, v 0 = some a ∧ v 1 = some b ∧
        (BuiltHost F (prefixReduct (shaped c H))).binary () a b
      rw [← e,← e 1]
      have l := step_edge (oldSymbols c) d H t f u
      rw [shape_old] at l
      exact l y p

end SparseFO
