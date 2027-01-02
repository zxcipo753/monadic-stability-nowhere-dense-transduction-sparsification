module
public import SparseFO.CompiledFiles

@[expose] public section
open Function Finset
namespace SparseFO
def boundDigits (k b : ℕ) (p : LoopBound × LoopBound) :=
  [k,b,p.1.coeff,p.1.power,p.2.coeff,p.2.power]

def boundWord (k b : ℕ) (p : LoopBound × LoopBound) :=
  (boundDigits k b p).flatMap unaryTrack

def parsePlans (word : List Bool) : (ℕ × ℕ) × (LoopBound × LoopBound) :=
  let v := fun i => scanReply word i 0
  ((v 0,v 1),⟨v 2,v 3⟩,⟨v 4,v 5⟩)

theorem parse_plans (k b : ℕ) (p : LoopBound × LoopBound) :
    parsePlans (boundWord k b p) = ((k,b),p) := by
  have read (i : ℕ) (m : i < 6) :
      scanReply (boundWord k b p) i 0 = (boundDigits k b p)[i]'m := by
    have e := scan_words (boundDigits k b p) id (i := i) m
    exact e
  rw [parsePlans]
  dsimp only
  rw [read _ (by decide),read _ (by decide),read _ (by decide),read _ (by decide),
    read _ (by decide),read _ (by decide)]
  rfl

variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] {w : ℕ}
    [Fintype (L 0)] [Encodable (L 0)] [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    (c : SymbolIndex L) (a : Fits L w) (r : ℕ)

def compileWord (word : List Bool) (t : ℕ) :=
  (compileRound c a r word t).map fun z => boundWord z.1 z.2 (compiledPlans c a z.1)

def numberSearch (b : ℕ → ℕ) (t : ℕ) :=
  compileWord c a r (printReplies b (StageLimit t)) t

variable (h : LadderBook L)

def expectedWord := boundWord (Cutoff c h a)
  (ShallowLimit c h a r (Cutoff c h a)) (compiledPlans c a (Cutoff c h a))

theorem compiler_halts {t} (le : finishBy c a r h ≤ t) :
    numberSearch c a r (QueryReplies h) t = some (expectedWord c a r h) := by
  unfold numberSearch compileWord
  change Option.map _ (compileRound c a r (sampleReplies h t) t) = _
  rw [round_complete c a r h le]; rfl

theorem compiler_sound {t word} (e : numberSearch c a r (QueryReplies h) t = some word) :
    parsePlans word = (compiledBounds c a r h,compiledPlans c a (Cutoff c h a)) := by
  obtain ⟨y,u,rfl⟩ := Option.map_eq_some_iff.mp e
  rw [round_sound c a r h u,parse_plans]
  rfl

end SparseFO
