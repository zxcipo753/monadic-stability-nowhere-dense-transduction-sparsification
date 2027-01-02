module
public import SparseFO.RackStepDeck

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} [ShelfKeys L] {I A U B X : Type} [DecidableEq I]
    [Fintype I] [Encodable I] [Fintype A] [Encodable A] [DecidableEq B] [Fintype B]
    [Encodable B] {F : Description L I A U B} (d : DescriptionWiring F) (h : WiredBounds L)

def stepClass (F : Description L I A U B) (h : WiredBounds L) :
    Structures (StepSymbol L (LocalPalette F)) := fun Y E =>
  ∃ (X : Type) (_ : Nontrivial X) (D : StructureOn L (Option X)),
    NumericalTheory h _ D ∧ Interp (prefixReduct D) (SortCheck F) Empty.elim ∧
    (⟨Y,E⟩ : Σ Z, StructureOn (StepSymbol L (LocalPalette F)) Z) = ⟨_,stepStructure F D⟩

def stepGoal {P : Type} [Encodable P]
    {p : Bare (ColorLang (StepSymbol L (LocalPalette F)) P) Empty} (w : Wiring p) :=
  let c := shelfIndex L
  FormulaCode.both (manyPoints Empty.elim) (.both (WiredSentence (oldSymbols c) (wiredSort d))
    (deckSentence (colorDeck (stepDeck c d) (id : P → P)) w))

def stepFrame (P : Type) [Encodable P] :
    GroundFamily (InputColors (stepClass F h) P) where
  laws := shapeRules (L := L)
  reply := numericalReply h
  goal := stepGoal d
  exactModel := by
    intro p w
    let c := shelfIndex L
    constructor
    · rintro ⟨Y,H,t⟩
      let D := shaped c H
      have m : NumericalTheory h _ D := ⟨inferInstance,fun i =>
        (shape_rules H h i).mp (t (i+1) _ rfl)⟩
      have v : CodeSat H (stepGoal d w) [] := t 0 _ rfl
      rw [stepGoal,CodeSat,CodeSat,many_points,wired_sentence,shape_old] at v
      exact ⟨_,_,⟨_,_,⟨Y,v.1,D,m,v.2.1,rfl⟩,rfl⟩,
        (((step_deck c d H).colors (id : P → P)).sentence w).mp v.2.2⟩
    rintro ⟨Y,_,⟨E,M,⟨X,rich,D,m,s,e⟩,rfl⟩,v⟩
    cases e
    let R := stepRep F (prefixReduct D)
    let x := Classical.arbitrary X
    let H := colorOver (shapeTable c D x) R M
    have e : shaped c H = D := (shaped_over c _ R M).trans (shape_table c D x)
    refine ⟨X,H,?_⟩
    rintro (_|i) z eq
    · cases eq
      rw [stepGoal,CodeSat,CodeSat,many_points,wired_sentence,shape_old]
      refine ⟨rich,by change Interp (prefixReduct (shaped c H)) _ _; rw [e]; exact s,?_⟩
      apply (((step_deck c d H).colors (id : P → P)).sentence w).mpr
      have u : pigment H R = M := color_over M step_onto (fun _ _ _ _ => step_single)
      rw [e,comp_id,u]
      exact v
    cases eq
    exact (shape_rules H h i).mpr (by change Interp (shaped c H) _ _; rw [e]; exact m.2 i)

variable [Fintype U]

omit [Encodable I] [Encodable A] [DecidableEq B] [Encodable B] in
theorem step_low : SingletonBounds (stepClass F h) := by
  let _ := shelf_fibers L
  intro P _ p
  obtain ⟨n,b⟩ := large_step_bound F _ (numerical_stability h) (restoreSlots p)
  refine ⟨n,?_⟩
  rintro Y E ⟨X,rich,D,m,t,e⟩
  cases e
  rintro M ⟨a,q,u⟩
  apply b ⟨X,rich,D,m,t,BuiltHost F (prefixReduct D),rfl,M⟩
  exact ⟨a,q,fun i j => (restore_slots _ _ _ p M _).symm.trans (u i j)⟩

end SparseFO
