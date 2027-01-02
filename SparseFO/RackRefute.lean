module
public import SparseFO.RackDensity

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} {K : Structures L} {V P X : Type}

/-- Compilation of sentences over a family, allowing arbitrary models
of the generated countable theory and a change of the carrier. -/
structure GroundFamily (K : Structures L) where
  laws : OracleRules
  reply : ℕ → ℕ
  goal : {p : Bare L Empty} → Wiring p → FormulaCode
  exactModel : ∀ {p : Bare L Empty} (d : Wiring p),
    HasModel (OracleTheory laws reply (goal d)) ↔
      ∃ (X : Type) (D : StructureOn L X), K X D ∧ Interp D p Empty.elim

variable (F : GroundFamily K) {p : ℕ → Bare L Empty} (d : ∀ n, Wiring (p n))

def refuteAt (s : ℕ) :=
  RecordedRun F.laws F.reply (fun n => F.goal (d n)) s

def Refutable (p : ℕ → Bare L Empty) (K : Structures L) :=
  ∃ n, ∀ X D, K X D → ¬ Interp D (p n) Empty.elim

theorem refute_hit (h : Refutable p K) : ∃ s n, refuteAt F d s = some n := by
  obtain ⟨n,no⟩ := h
  apply stage_complete
  exact ⟨n,fun u => by
    obtain ⟨_,_,mem,t⟩ := (F.exactModel (d n)).mp u
    exact no _ _ mem t⟩

def firstRefutation (h : Refutable p K) :=
  firstSome (refuteAt F d) (refute_hit F d h)

def refutedNumber (h : Refutable p K) :=
  (refuteAt F d (firstRefutation F d h)).getD 0

theorem refuted_number (h : Refutable p K) :
    let s := firstRefutation F d h
    let n := refutedNumber F d h
    (∀ b, (∀ i < StageLimit s, F.reply i = b i) →
      RecordedRun F.laws b (fun z => F.goal (d z)) s = some n) ∧
    ∀ X D, K X D → ¬ Interp D (p n) Empty.elim := by
  intro s n
  obtain ⟨m,e,_⟩ := first_some (refuteAt F d) (refute_hit F d h)
  change refuteAt F d s = some m at e
  have hit : refuteAt F d s = some n := by
    dsimp only [n,refutedNumber,← show s = firstRefutation F d h from rfl]
    rw [e]
    rfl
  constructor
  · intro b same
    rw [← stage_replay F.laws _ _ _ _ same]
    exact hit
  intro X D mem u
  exact stage_sound _ _ _ hit ((F.exactModel (d n)).mpr ⟨X,D,mem,u⟩)

def wireColors : {P V Q : Type} → {p : RealFO L Q V} → (g : Q → P) →
    Wiring p → Wiring (NameColors g p)
  | _,_,_,_,_,.eq => .eq
  | _,_,_,_,_,.atom => .atom
  | _,_,_,_,_,.mark => .atom
  | _,_,_,_,g,.neg t => .neg (wireColors g t)
  | _,_,_,_,g,.conj t u => .conj (wireColors g t) (wireColors g u)
  | _,_,_,_,g,@Wiring.allOf _ _ _ J _ _ _ t => .allOf (J := J) fun i => wireColors g (t i)
  | _,_,_,_,g,@Wiring.ex _ _ _ J _ _ _ t => .ex (J := J) (wireColors g t)
  | _,_,_,_,g,@Wiring.subst _ _ _ _ _ h _ _ t => .subst (wireColors (g ∘ h) t)

def wiredColorPair {f : RealFO L P Bool} (u : Wiring f) :
    Wiring (RealFO.subst id (EndPair (.inl ()) (.inr ()) : Bool → TwoRoles) (NameColors id f)) :=
  .subst (wireColors id u)

end SparseFO
