module
public import SparseFO.RackOptional

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} {V X : Type} (c : SymbolIndex L) (H : CountModel X)

def rBool (b : Bool) : RawCheck V := fun _ => if b then .eq 0 0 else .neg (.eq 0 0)

theorem r_bool (b : Bool) (f : V → ℕ) (u : List X) :
    CodeSat H (rBool b f) u ↔ b = true := by cases b <;> simp [rBool,CodeSat]

def shapeDeck : CodeDeck L Bool Unit where
  domain _ := rBool true
  equal t := fun f => if t (.inl ()) then
    rBoth (rBool (t (.inr ()))) (fun g => .eq (g (.inl (),())) (g (.inr (),()))) f
    else rBool (!(t (.inr ()))) f
  test r t := fun f => shapedCell c r t (fun i => f (i,()))

def shapeMap (b : Bool) (w : Unit → X) (y : Option X) := fillMode b (w ()) = y

theorem shape_deck : GoodDeck H (shapeDeck c) shapeMap (shaped c H) where
  onto
    | none => ⟨false,fun _ => H.point,rfl⟩
    | some x => ⟨true,fun _ => x,rfl⟩
  domain i f u := (r_bool H true f u).trans ⟨fun _ => ⟨_,rfl⟩,fun _ => rfl⟩
  equal := by
    intro t f u v e
    dsimp only
    rw [← show fillMode (t (.inl ())) _ = v (.inl ()) from e (.inl ()),
      ← show fillMode (t (.inr ())) _ = v (.inr ()) from e (.inr ())]
    cases h : t (.inl ()) <;> cases g : t (.inr ()) <;>
      simp [shapeDeck,rBoth,rBool,CodeSat,h,g,fillMode]
  test r t f u v e := (shaped_cell c r t H (fun i => f (i,())) u).trans
    (iff_of_eq (congrArg (shaped c H _ r) (funext e)))

variable [ShelfKeys L] (h : WiredBounds L)

def shapeRules : OracleRules :=
  fun i n => deckSentence (shapeDeck (shelfIndex L)) (wireForbid i (n+1))

theorem shape_rules (i : ℕ) :
    CodeSat H (shapeRules (L := L) i (numericalReply h i)) [] ↔
      Interp (shaped (shelfIndex L) H) (ForbidLadder (PrintedQuestions L i)
        (numericalReply h i+1)) Empty.elim :=
  (shape_deck _ H).sentence (wireForbid i _)

end SparseFO
