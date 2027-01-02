module
public import SparseFO.RackGraphCode

@[expose] public section
open Function Finset
namespace SparseFO

open Encodable
variable {L : ℕ → Type} {V X : Type} {p : Bare L TwoRoles}

def wireWalkTest (w : Wiring p) (i : V) :
    (r : ℕ) → (f : Fin (r+1) → V) → Wiring (WalkTest p i r f)
  | 0,_ => .eq
  | r+1,f => .conj (.neg (.conj (.neg .eq) (.neg (.subst w))))
      (wireWalkTest w i r (f ∘ Fin.succ))

def wireMinorTest (w : Wiring p) (r n : ℕ) : Wiring (MinorFormula p r n) :=
  .ex (.subst (.conj
    (.allOf fun _ => .allOf fun _ => .allOf fun _ => wireWalkTest w _ r _)
    (.conj (.allOf fun _ => .allOf fun _ => .allOf fun _ => .neg .eq)
      (.allOf fun _ => .subst w))))

def belowMinors (b : ℕ → ℕ) (X : Type) (G : X → X → Prop) :=
  Nonempty X ∧ ∀ r, ¬ CliqueMinor G r (b r)

def graphClass (b : ℕ → ℕ) (P : Type) :=
  InputColors (GraphInputs (belowMinors b)) P

theorem graph_class (b : ℕ → ℕ) (P : Type) [Finite P] : SingletonBounds (graphClass b P) :=
  input_colors (graph_singletons (K := belowMinors b)
    (fun r => ⟨b r,fun _ _ g => g.2 r⟩))

variable (P : Type) [Encodable P] (b : ℕ → ℕ)

def graphIndex : SymbolIndex (GSignature P) := ⟨encode,encode_injective⟩

def graphLaw : OracleRules := fun r n =>
  let e : Bare (GSignature P) TwoRoles := .atom (k := 2) (.inl (0,1)) (twoPlaces (.inl ()) (.inr ()))
  WiredSentence (graphIndex P) (gWiring (.neg (wireMinorTest (p := e) .atom r n)))

def graphObjective {p : Bare (GSignature P) Empty} (u : Wiring p) :=
  WiredSentence (graphIndex P) (gWiring u)

theorem graph_objective (H : CountModel X) {q : Bare (GSignature P) Empty} (u : Wiring q) :
    CodeSat H (graphObjective P u) [] ↔ Interp (gModel (DecodedModel (graphIndex P) H)) q Empty.elim :=
  (wired_sentence _ _ _).trans (g_normalize _ _ _ _)

theorem graph_law (H : CountModel X) (r n : ℕ) :
    CodeSat H (graphLaw P r n) [] ↔ ¬ CliqueMinor (gEdge (DecodedModel (graphIndex P) H)) r n := by
  let e : Bare (GSignature P) TwoRoles :=
    .atom (k := 2) (.inl (0,1)) (twoPlaces (.inl ()) (.inr ()))
  exact (graph_objective P H (.neg (wireMinorTest (p := e) .atom r n))).trans
    (not_congr (minor_formula _ _ _ _))

def graphFrame : GroundFamily (graphClass b P) where
  laws := graphLaw P
  reply := b
  goal := graphObjective P
  exactModel := by
    intro q u
    constructor
    · rintro ⟨Y,H,t⟩
      let D := DecodedModel (graphIndex P) H
      have e : belowMinors b Y (gEdge D) :=
        ⟨⟨H.point⟩,fun r => (graph_law P H r _).mp (t (r+1) _ rfl)⟩
      exact ⟨_,_,⟨_,_,⟨_,e,g_simple D,rfl⟩,rfl⟩,(graph_objective P H u).mp (t 0 _ rfl)⟩
    rintro ⟨Y,_,⟨_,m,⟨G,⟨⟨x⟩,no⟩,s,rfl⟩,rfl⟩,good⟩
    let D := Colored (AdjacencyData G) m
    let H := NumberedModel (graphIndex P) D x
    have e : gModel (DecodedModel (graphIndex P) H) = D := by
      rw [show DecodedModel (graphIndex P) H = D from numbered_model _ _ _,g_recover s]
    refine ⟨Y,H,?_⟩
    rintro (_|r) z eq
    · cases eq
      exact (graph_objective P H u).mpr (e.symm ▸ good)
    cases eq
    have edge : gEdge (DecodedModel (graphIndex P) H) = G :=
      congrArg gRaw e
    exact (graph_law P H _ _).mpr (by rw [edge]; exact no r)

end SparseFO
