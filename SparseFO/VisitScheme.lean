module
public import SparseFO.OrderedInputs
public import SparseFO.ArityCosts

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} {m k : ℕ}

def denseEntries (L : ℕ → Type) [Fintype (SymbolSet L)] (m : ℕ) :=
  ∑ t : SymbolSet L, m^t.1

theorem dense_entries [Fintype (SymbolSet L)] (a : Fits L (k+1)) (m : ℕ) :
    denseEntries L m ≤ Fintype.card (SymbolSet L) * (m+2)^(k+2) := by
  have h (t : SymbolSet L) : m^t.1 ≤ (m+2)^(k+2) :=
    (Nat.pow_le_pow_left (by omega : m ≤ m+2) _).trans
      (Nat.pow_le_pow_right (by omega) (letter_width a t))
  exact (sum_le_sum (s := univ) (fun t _ => h t)).trans (by simp)

/-- Each recursive level uses a single vocabulary and a fixed range
of tags. These data are shared across all inputs and all prefixes. -/
inductive VisitScheme : (ℕ → Type) → ℕ → Type 1 where
  | base {L : ℕ → Type} [Fintype (L 0)] [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
      [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
      (c : SymbolIndex L) (a : Fits L 1) : VisitScheme L 0
  | extend {L : ℕ → Type} {k : ℕ} [Fintype (L 0)] [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
      [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
      (c : SymbolIndex L) (a : Fits L (k+2)) (cut : ℕ)
      (child : VisitScheme (StepSymbol L (outputNames (UniversalSchedule a) cut)) k) :
        VisitScheme L (k+1)

abbrev oldVertices (S : ℕ → SchemeData L) (R : InputFamily L m) (i : Fin m) (t : ℕ) :=
  SchemeVertex (WithEmpty S t) (prefixReduct (extensionData R i))

def childInput (S : ℕ → SchemeData L) (R : InputFamily L m) (i : Fin m)
    {cut : ℕ} (j : Fin (cut+2)) :=
  let _ : Finite (oldVertices S R i j) := finite_host _ _
  indexedCopy (prefixStep S (extensionData R i) j)

def prefixRows [Fintype (L 0)] [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)] (c : SymbolIndex L)
    {w : ℕ} (a : Fits L w) (R : InputFamily L m) (v : Fin m → ℕ) :=
  ∀ i, VisitsOn c a (0 : Fin (i.val+1)) (restrictionInput R i) (v i)

/-- Count dense entries at each input, visits to the answer tables on
all its prefixes and the corresponding charges on the smaller arities. -/
def visitTree : {L : ℕ → Type} → {k m : ℕ} → VisitScheme L k → InputFamily L m → ℕ → Prop
  | L,_,m,@VisitScheme.base _ f z e p q c a,R,b =>
    letI := f
    letI := z
    letI := e
    letI := p
    letI := q
    ∃ v, prefixRows c a R v ∧ b = denseEntries L m + ∑ i, v i
  | L,_,m,@VisitScheme.extend _ _ f z e p q c a cut child,R,b =>
    letI := f
    letI := z
    letI := e
    letI := p
    letI := q
    ∃ (v u : Fin m → ℕ) (j : Fin m → Fin (cut+2)), prefixRows c a R v ∧
      (∀ i, DecodedAt (UniversalSchedule a) cut (prefixReduct (extensionData R i)) (j i) ∧
        visitTree child (childInput (UniversalSchedule a) R i (j i)) (u i)) ∧
      b = denseEntries L m + ∑ i, (v i + u i)

def RunsWithin (plan : VisitScheme L k) (K : Structures L) :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ m (R : InputFamily L m), K _ (inputFamily R) →
    ∃ b, visitTree plan R b ∧ (b:ℝ) ≤ C*((m:ℝ)+2)^((k:ℝ)+3+ε)

end
end SparseFO
