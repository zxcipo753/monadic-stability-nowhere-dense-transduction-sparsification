module
public import SparseFO.RackPlotStable

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} [ShelfKeys L] {I A U B X : Type} [DecidableEq I]
    [Fintype I] [Encodable I] [Fintype A] [Encodable A]
    {F : Description L I A U B} (d : DescriptionWiring F) (h : WiredBounds L)

def wiredSort : Wiring (SortCheck F) := .conj (wireKernelCheck d.book) (.allOf d.steps)

def plotGoal {P : Type} [Encodable P] {p : Bare (ColorLang (PlotLang A) P) Empty} (w : Wiring p) :=
  let c := evenIndex (shelfIndex L)
  FormulaCode.both (manyPoints Empty.elim) (.both (WiredSentence c (wiredSort d))
    (deckSentence (colorDeck (plotDeck c d.book) (id : P → P)) w))

def plotFrame (P : Type) [Encodable P] :
    GroundFamily (InputColors (plotFamily F (NumericalTheory h)) P) where
  laws := generatedRules (evenIndex (shelfIndex L))
  reply := numericalReply h
  goal := plotGoal d
  exactModel := by
    intro p w
    let c := evenIndex (shelfIndex L)
    constructor
    · rintro ⟨Y,H,t⟩
      let D := DecodedModel c H
      have m : NumericalTheory h Y D := ⟨⟨H.point⟩,fun i =>
        (wired_sentence c H (wireForbid i _)).mp (t (i+1) _ rfl)⟩
      have v : CodeSat H (plotGoal d w) [] := t 0 _ rfl
      rw [plotGoal,CodeSat,CodeSat,many_points,wired_sentence] at v
      let s : PlotInput F (NumericalTheory h) := ⟨Y,v.1,D,m,v.2.1⟩
      exact ⟨_,_,⟨_,_,family_mem _ s,rfl⟩,
        (((plot_deck c d.book H).colors (id : P → P)).sentence w).mp v.2.2⟩
    rintro ⟨Y,_,⟨E,M,⟨s,e⟩,rfl⟩,v⟩
    cases e
    let X := s.carrier
    let D := s.facts
    let R := PresentsNode F.book D
    let x := s.mem.1.some
    let H := colorOver (NumberedModel c D x) R M
    have e : DecodedModel c H = D := (even_decoded (shelfIndex L) R M).trans
      (numbered_model c D x)
    refine ⟨X,H,?_⟩
    rintro (_|i) z eq
    · cases eq
      change CodeSat H (plotGoal d w) []
      rw [plotGoal,CodeSat,CodeSat,many_points,wired_sentence]
      refine ⟨s.rich,by change Interp (DecodedModel c H) _ _; rw [e]; exact s.ok,?_⟩
      apply (((plot_deck c d.book H).colors (id : P → P)).sentence w).mpr
      have u : pigment H R = M := color_over M (fun y => ⟨_,code_onto _ y⟩)
        (fun _ _ _ _ => code_single _)
      rw [e,comp_id,u]
      exact v
    cases eq
    exact (wired_sentence c H (wireForbid i _)).mpr (by rw [e]; exact s.mem.2 i)

def plotPrices : WiredBounds (PlotLang A) :=
  let _ := shelf_fibers L
  paletteBounds (K := plotFamily F (NumericalTheory h)) (fun P _ _ => plotFrame d h P)
    (plot_low _ _ (numerical_stability h))

theorem plot_prices : Controls (plotFamily F (NumericalTheory h)) (plotPrices d h) := by
  let _ := shelf_fibers L
  exact palette_bounds (fun P _ _ => plotFrame d h P)
    (plot_low _ _ (numerical_stability h)) (fun _ _ m _ => m)

end SparseFO
