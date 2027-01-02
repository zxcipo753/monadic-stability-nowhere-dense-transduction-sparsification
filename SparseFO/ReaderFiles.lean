module
public import SparseFO.SearchFiles

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    [Fintype (L 0)] [Encodable (L 0)] [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    (c : SymbolIndex L) {w m : ℕ} (a : Fits L w)

def streamPlans (k : ℕ) := ((imageLimits c a k).1,searchLimit c a k)

def writeTrials (k b : ℕ) : CompilerFiles :=
  (boundWord k b (streamPlans c a k),fixedImage c a k,(searchFiles c a k).bytes)

def compileTrials (r : ℕ) (b : ℕ → ℕ) (t : ℕ) : Option CompilerFiles :=
  (makeImages c a r b t).map fun z =>
    let v := (parsePlans z.1).1
    writeTrials c a v.1 v.2

def trialReader (a : Fits L w) (z : CompilerFiles) :=
  SharedReader (WithEmpty (UniversalSchedule a)) ((parsePlans z.1).1.1+1)

def trialDescription (a : Fits L w) (z : CompilerFiles) :=
  UniversalSchedule a (parsePlans z.1).1.1

variable (r : ℕ) (h : LadderBook L)

theorem issued_trials :
    let t := Nat.find (image_termination c a r h)
    let k := Cutoff c h a
    let b := ShallowLimit c h a r k
    t ≤ finishBy c a r h ∧
    ∀ g, (∀ i < StageLimit t, g i = QueryReplies h i) →
      (∀ j < t, compileTrials c a r g j = none) ∧
      compileTrials c a r g t = some (writeTrials c a k b) := by
  intro t k b
  have eq : makeImages c a r (QueryReplies h) t = some (printImages c a k b) := by
    exact (Option.some_get (Nat.find_spec (image_termination c a r h))).symm.trans
      (congrArg some (installed_images c a r h))
  refine ⟨Nat.find_min' (image_termination c a r h) ?_,?_⟩
  · rw [produce_images c a r h le_rfl]; rfl
  intro g valid
  have h' := image_replies c a r t g (QueryReplies h) valid
  constructor
  · intro j v
    have z := Option.not_isSome_iff_eq_none.mp (Nat.find_min (image_termination c a r h) v)
    rw [compileTrials,h' j v.le,z]; rfl
  rw [compileTrials,h' t le_rfl,eq,Option.map_some]
  simp only [printImages,parse_plans]

theorem trial_termination :
    ∃ t, (compileTrials c a r (QueryReplies h) t).isSome = true := by
  refine ⟨Nat.find (image_termination c a r h),?_⟩
  rw [((issued_trials c a r h).2 (QueryReplies h) (fun _ _ => rfl)).2]
  rfl

def getTrials (b : ℕ → ℕ) (u : ∃ t, (compileTrials c a r b t).isSome = true) :=
  (compileTrials c a r b (Nat.find u)).get (Nat.find_spec u)

theorem get_trials :
    getTrials c a r (QueryReplies h) (trial_termination c a r h) =
      writeTrials c a (Cutoff c h a) (ShallowLimit c h a r (Cutoff c h a)) := by
  let u := trial_termination c a r h
  let t := Nat.find (image_termination c a r h)
  obtain ⟨no,yes⟩ := (issued_trials c a r h).2 (QueryReplies h) (fun _ _ => rfl)
  have eq : Nat.find u = t := by
    apply le_antisymm (Nat.find_min' u (by rw [yes]; rfl))
    apply le_of_not_gt
    intro v
    have e := Nat.find_spec u
    rw [no _ v] at e
    cases e
  apply Option.some.inj
  exact (Option.some_get (Nat.find_spec u)).trans (by rw [eq]; exact yes)

end SparseFO
