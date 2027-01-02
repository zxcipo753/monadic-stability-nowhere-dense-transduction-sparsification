module
public import SparseFO.RackStepTags

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} {I A U B X V T P : Type} [DecidableEq I] [Fintype I]
    [Fintype A] [Encodable A] [DecidableEq B] {F : Description L I A U B}
    {D : StructureOn L X} (c : SymbolIndex L) (d : DescriptionWiring F) (H : CountModel X)

def stepColor (s : Option (PortLabels B)) (i : I) (r : LocalPalette F) : RawCheck A :=
  match s,r with
  | some (some none),.base | some none,.marker => rBool true
  | some (some (some (false,b))),.left a | some (some (some (true,b))),.right a =>
      rBool (decide (a = b))
  | some none,.truth z => rWire c (p := RealFO.atom z (Fin.elim0 : Fin 0 → A)) .atom
  | some (some none),.data a => fun f => rWire c (wireUnary d a (Point i)) (f ∘ Prod.snd)
  | _,_ => rBool false

theorem step_color (i : I) (f : A → ℕ) (u : List X) (y : QNode F.book (DecodedModel c H))
    (e : PresentsNode F.book (DecodedModel c H) i (Lookup H.point u ∘ f) y)
    (s : Option (PortLabels B)) (r : LocalPalette F) :
    CodeSat H (stepColor c d s i r f) u ↔
      ∃ v, stepPort s y = some v ∧ (BuiltHost F (DecodedModel c H)).unary r v := by
  rcases s with _|(_|(_|⟨_|_,b⟩)) <;> cases r <;>
    simp [stepColor,r_bool,stepPort,PortVertex,BuiltHost,GraphHost,Mark]
  · exact (acc_wire H c (p := RealFO.atom _ Fin.elim0) .atom f u).trans
      (iff_of_eq (congrArg (DecodedModel c H 0 _) (funext fun j => j.elim0)))
  · exact acc_Q c H (wireUnary d _) (Point i) (f ∘ Prod.snd) u (Point y) (fun _ => e)

def stepEdge (t : Fin 2 → StepTag B I) : RawCheck (Fin 2 × A) :=
  match (t 0).1,(t 1).1 with
  | some s,some r => rWire c (wireContact d 0 1 s r (Prod.snd ∘ t))
  | _,_ => rBool false

theorem step_edge (t : Fin 2 → StepTag B I) (f : Fin 2 × A → ℕ) (u : List X)
    (y : Fin 2 → QNode F.book (DecodedModel c H))
    (h : Shows F.book (DecodedModel c H) (Prod.snd ∘ t) (Lookup H.point u ∘ f) y) :
    CodeSat H (stepEdge c d t f) u ↔
      ∃ v w, stepPort (t 0).1 (y 0) = some v ∧ stepPort (t 1).1 (y 1) = some w ∧
        (BuiltHost F (DecodedModel c H)).binary () v w := by
  rw [stepEdge]
  cases (t 0).1 <;> cases (t 1).1 <;> simp [stepPort,r_bool]
  next s r =>
    exact (acc_Q c H (wireContact d 0 1 s r) _ f u y h).trans (port_contact F _ _ _ _ y)

end SparseFO
