module
public import SparseFO.GeneratorPath

@[expose] public section
open Function Finset
namespace SparseFO


variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    [Fintype (L 0)] [Encodable (L 0)] [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    (c : SymbolIndex L) {w m : ℕ} (a : Fits L w) [ReadableKey (Σ n, L n)]

/-- The first read of a positive trial takes the parity and quotient
of its predecessor. The next instructions are independent of that number. -/
def takeIndex (i : ℕ) : Feed (Option (ℕ ⊕ ℕ)) :=
  .read (.parity i) fun z => .branch z.1 fun
    | false => .read (.save (some z.2)) fun v => .save (v.map Sum.inl)
    | true => .read (.save (some z.2)) fun v => .save (v.map Sum.inr)

def takeFile : Option (ℕ ⊕ ℕ) → RecordFeed (Installer L)
  | none => .store (installProduct a 0)
  | some (.inl n) => .store (installProduct a n)
  | some (.inr n) => .take (putFile L n).code fun u => .store (u.getD (installProduct a 0))

def indexEntry : ℕ → TrialStack
  | 0 => .build (.op .eq .size (.lit 0)) fun p =>
      .build (markerTree L).code fun q => .publish p q
  | i+1 => .parse (.low (takeIndex i) (takeFile a)) fun z =>
      .openCase (.emit (forgeBoth c i z).1 (forgeBoth c i z).2)

theorem entry_index (i : ℕ) :
    indexEntry c a i = stageTrial ((uniformMill c a).start i) := by
  cases i with
  | zero => rfl
  | succ j =>
    have n : takeIndex j = (readKey (ℕ ⊕ ℕ) j).code := by
      unfold takeIndex
      congr 1
      funext z
      congr 1
      funext b
      cases b <;> rfl
    have h : RecordFeed.low (takeIndex j) (takeFile a) = (readSchedule a j).code := by
      rw [n]
      unfold readSchedule Stock.change BinJob.openField
      dsimp only
      congr 1
      funext b
      rcases b with _|i|i <;> rfl
    rw [indexEntry,h]
    rfl

def Issues (e : EnumPlan) (i t : ℕ) (z : Prog × Prog) :=
  ∃ d, MillPath e (indexEntry c a i) d (.publish z.1 z.2) ∧ t = 1+d+1

theorem issues (e : EnumPlan) (i t : ℕ) (z : Prog × Prog) :
    Issues c a e i t z ↔ t = (uniformMill c a).moves i ∧ z = requestTrial c a i := by
  have f : (uniformMill c a).pair i = requestTrial c a i := congrFun (uniform_pair c a) i
  rw [← f]
  change _ ↔ t = ((uniformMill c a).start i).moves ∧ z = ((uniformMill c a).start i).pair
  rw [← delivery_exact e]
  unfold Issues
  rw [entry_index]
  constructor
  · rintro ⟨d,r,h⟩
    exact ⟨_,begin_move e (y := stageTrial ((uniformMill c a).start i)) rfl r,h⟩
  rintro ⟨d,r,h⟩
  generalize eq : (uniformMill c a).start i = p at *
  cases r with
  | tick u q =>
    rw [trialStep] at u
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj u
    exact ⟨_,q,h⟩

end SparseFO
