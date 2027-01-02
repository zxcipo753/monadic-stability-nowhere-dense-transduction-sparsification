module
public import SparseFO.IssueEstimate
public import SparseFO.RackBase

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} [ShelfKeys L] {k m w : ℕ}

/-- A transition reads the returned value of the shorter prefix. -/
abbrev RackRound (a : Fits L w) :=
  ∀ m, InputFamily L (m+1) → RackOutput a m → RackOutput a (m+1) → ℕ → Prop

abbrev RackCode (a : Fits L w) :=
  ∀ m, InputFamily L m → RackOutput a m → ℕ → Prop

abbrev RackLevel (k : ℕ) :=
  ∀ (L : ℕ → Type) [ShelfKeys L] (a : Fits L (k+1)), RackCode a

def rackStart (a : Fits L w) (D : InputFamily L 0) : RackOutput a 0 :=
  ⟨0,markerRack _ (fun r => inputValue D 0 r Fin.elim0)⟩

def startVisits (L : ℕ → Type) [ShelfKeys L] := 4 + 2 * Fintype.card (SymbolSet L)

def rackSeries (a : Fits L w) (step : RackRound a) : RackCode a
  | 0,D,r,t => r = rackStart a D ∧ t = startVisits L
  | m+1,D,r,t => ∃ q b d, rackSeries a step m (dropFirst D) q b ∧ step m D q r d ∧ t = b+d

/-- Table passes. The first allowance covers normalization and copying
the shorter input. The second covers the inverse map, isolated vertex,
colors and slices. A full pass per symbol is allowed at both sizes. -/
def tableFactor (a : Fits L w) (j : ℕ) : ℕ :=
  let T := rackTags a j
  letI := extensionKeys L T
  16*(w+2)*(Fintype.card (SymbolSet L)+Fintype.card (SymbolSet (StepSymbol L T))+1)

def tablePass (a : Fits L (k+1)) (q : RackOutput a m) :=
  tableFactor a q.1 * ((m+1+2)^(k+2) + (q.2.size+3)^(k+2))

variable [PagePlan]

def bottomRound (a : Fits L 1) : RackRound a := fun m D q r t =>
  let H := q.2
  let T := rackTags a q.1
  letI := baseInk L T
  letI := baseLabels L T
  ∃ d, Fired a (rackReader a q.1) (smallReader L T) (finSuccEquiv H.size)
    (basePanel D H) (id ∘ Option.map H.point ∘ finSuccEquiv m) r d ∧
    t = tablePass (k := 0) a q + d

def childRound (a : Fits L (k+2)) (run : RackLevel k) : RackRound a := fun m D q r t =>
  let H := q.2
  let T := rackTags a q.1
  letI := extensionKeys L T
  let b := lower_fits (T := T) a
  ∃ (u : RackOutput b (H.size+1)) (l d : ℕ),
    run _ b _ (rackChild D H) u l ∧
    Fired a (rackReader a q.1) (rackReader b u.1) (Equiv.refl _) u.2.graph
      ((u.2.point ∘ (finSuccEquiv H.size).symm) ∘ Option.map H.point ∘ finSuccEquiv m) r d ∧
    t = tablePass a q + (l+d)

/-- The two loops are on excess arity and on prefix length. The guard
loop inside each round terminates on its first successful graph test. -/
def rackProgram : (k : ℕ) → RackLevel k
  | 0 => fun _ _ a => rackSeries a (bottomRound a)
  | k+1 => fun _ _ a => rackSeries a (childRound a (rackProgram k))

def FunctionalRack (a : Fits L w) (run : RackCode a) :=
  ∀ m D q r t v, run m D q t → run m D r v → q = r ∧ t = v

omit [PagePlan] in
theorem rack_series_unique (a : Fits L w) (step : RackRound a)
    (one : ∀ m D u q r t v, step m D u q t → step m D u r v → q = r ∧ t = v) :
    FunctionalRack a (rackSeries a step) := by
  intro m
  induction m with
  | zero =>
    rintro D q r t v ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩
  | succ m ih =>
    rintro D q r t v ⟨x,b,d,h,u,rfl⟩ ⟨y,c,e,g,w,rfl⟩
    obtain ⟨rfl,rfl⟩ := ih _ _ _ _ _ h g
    obtain ⟨rfl,rfl⟩ := one _ _ _ _ _ _ _ u w
    exact ⟨rfl,rfl⟩

theorem rack_unique (k : ℕ) (L : ℕ → Type) [ShelfKeys L] (a : Fits L (k+1)) :
    FunctionalRack a (rackProgram k L a) := by
  induction k generalizing L with
  | zero =>
    rw [rackProgram]
    apply rack_series_unique
    rintro m D u q r t v ⟨b,h,rfl⟩ ⟨c,g,rfl⟩
    let _ := baseInk L (rackTags a u.1)
    let _ := baseLabels L (rackTags a u.1)
    obtain ⟨rfl,rfl⟩ := fire_unique _ _ _ _ _ _ h g
    exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [rackProgram]
    apply rack_series_unique
    rintro m D u q r t v ⟨x,l,b,h,i,rfl⟩ ⟨y,d,c,g,j,rfl⟩
    let _ := extensionKeys L (rackTags a u.1)
    obtain ⟨rfl,rfl⟩ := ih _ _ _ _ _ _ _ _ h g
    obtain ⟨rfl,rfl⟩ := fire_unique _ _ _ _ _ _ i j
    exact ⟨rfl,rfl⟩

end SparseFO
