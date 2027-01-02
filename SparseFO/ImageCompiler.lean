module
public import SparseFO.ImageContracts

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    [Fintype (L 0)] [Encodable (L 0)] [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    (c : SymbolIndex L) {w : ℕ} (a : Fits L w)

abbrev CompilerFiles := List Bool × List Bool × List Bool

def printImages (k b : ℕ) : CompilerFiles :=
  (boundWord k b (imageLimits c a k),fixedImage c a k,localImage c a k)

def makeImages (r : ℕ) (b : ℕ → ℕ) (t : ℕ) : Option CompilerFiles :=
  (compileRound c a r (printReplies b (StageLimit t)) t).map fun z => printImages c a z.1 z.2

variable (r : ℕ) (h : LadderBook L)

theorem produce_images {t : ℕ} (l : finishBy c a r h ≤ t) :
    makeImages c a r (QueryReplies h) t =
      some (printImages c a (Cutoff c h a) (ShallowLimit c h a r (Cutoff c h a))) := by
  unfold makeImages
  change Option.map _ (compileRound c a r (sampleReplies h t) t) = _
  rw [round_complete c a r h l]; rfl

theorem image_termination :
    ∃ t, (makeImages c a r (QueryReplies h) t).isSome = true := by
  refine ⟨finishBy c a r h,?_⟩
  rw [produce_images c a r h le_rfl]; rfl

theorem image_replies (t : ℕ) (b b' : ℕ → ℕ) (eq : ∀ i < StageLimit t, b i = b' i) :
    ∀ u ≤ t, makeImages c a r b u = makeImages c a r b' u := by
  intro u l
  have e : printReplies b (StageLimit u) = printReplies b' (StageLimit u) := by
    unfold printReplies
    rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro j m
    rw [eq j (lt_of_lt_of_le (List.mem_range.mp m) (stage_mono l))]
  rw [makeImages,e,makeImages]

def installedImages (b : ℕ → ℕ) (u : ∃ t, (makeImages c a r b t).isSome = true) :=
  (makeImages c a r b (Nat.find u)).get (Nat.find_spec u)

theorem installed_images :
    installedImages c a r (QueryReplies h) (image_termination c a r h) =
      printImages c a (Cutoff c h a) (ShallowLimit c h a r (Cutoff c h a)) := by
  let t := Nat.find (image_termination c a r h)
  have eq := (Option.some_get (Nat.find_spec (image_termination c a r h))).symm
  change (compileRound c a r (sampleReplies h t) t).map _ =
    some (installedImages c a r (QueryReplies h) (image_termination c a r h)) at eq
  obtain ⟨z,u,g⟩ := Option.map_eq_some_iff.mp eq
  rw [← g,round_sound c a r h u]; rfl

theorem compiler_images :
    let z := installedImages c a r (QueryReplies h) (image_termination c a r h)
    let limits := parsePlans z.1
    let k := limits.1.1
    let b := limits.1.2
    let S := UniversalSchedule a
    CommonDecoder S k (Gamma h) ∧
    (∀ X D, Gamma h X D → PassesAt S D k) ∧
    (∀ X D, Gamma h X D → ∀ i ≤ k, PassesAt S D i →
      ¬ CliqueMinor ((BuiltHost (S i).desc D).binary ()) r b) ∧
    (∀ n (D : InputFamily L n),
      fileTime n (dataFiles D) z.2.1 ≤ limits.2.1.atSize n ∧
      fileTime n (dataFiles D) z.2.2 ≤ limits.2.2.atSize n) ∧
    ∀ n (D : InputFamily L n), Gamma h _ (inputFamily D) → ∀ x : Fin n, x.val = 0 →
      PortReport (S k) c x D k (imageValue n (dataFiles D) z.2.1).reverse ∧ Published c a x D h r k k ∧
      ∃ i ≤ k, FirstPass S (inputFamily D) i ∧
        PortReport (S i) c x D i (imageValue n (dataFiles D) z.2.2).reverse ∧ Published c a x D h r k i := by
  rw [installed_images]
  dsimp only [printImages]
  rw [parse_plans]
  obtain ⟨p,g,_,b⟩ := executable_decoder c h a r
  exact ⟨g _ (fun _ _ t _ => t),p,b,fun _ D => image_prices c a D _,
    fun _ D l => (image_guarantee c a h r D l).2.2⟩

end SparseFO
