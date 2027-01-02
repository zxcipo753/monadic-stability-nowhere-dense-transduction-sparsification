module
public import SparseFO.RackMount
public import SparseFO.RackData
public import SparseFO.AddressGrowth
public import SparseFO.AcceleratedRows

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} [ShelfKeys L] {w m n : ℕ}
    {T U W : Type} [Fintype U] [Encodable U]

scoped instance rackWiring (a : Fits L w) (j : ℕ) :
    SchemeWiring (WithEmpty (UniversalSchedule a) j) := by
  cases j with
  | zero => exact wireSchedule a 0
  | succ i => exact wireSchedule a i

abbrev rackTags (a : Fits L w) (j : ℕ) :=
  SchemeColors (WithEmpty (UniversalSchedule a) j)

abbrev rackReader (a : Fits L w) (j : ℕ) : GraphReader L (rackTags a j) :=
  LocalReader (WithEmpty (UniversalSchedule a) j).desc

abbrev RackOutput (a : Fits L w) (m : ℕ) := Σ j, RackFor (UniversalSchedule a) m j

def Represents (a : Fits L w) (D : InputFamily L m) (r : RackOutput a m) :=
  Stamped (UniversalSchedule a) (inputFamily D) r.1 r.2

abbrev issueTape (D : InputFamily L (m+1)) :=
  loadInput (shelfIndex L) 0 (sendInput D)

abbrev testNumbers (U : Type) [Fintype U] [Encodable U] :
    U ⊕ Empty ≃ Fin (Fintype.card (U ⊕ Empty)) := Encodable.fintypeEquivFin

abbrev windowNumbers (U : Type) [Fintype U] [Encodable U] (F : SchemeData L) [SchemeWiring F] :
    U ⊕ RowPalette F ≃ Fin (Fintype.card (U ⊕ RowPalette F)) := Encodable.fintypeEquivFin

variable (a : Fits L w) (R : GraphReader L T) (S : GraphReader (StepSymbol L T) U)
    (v : Fin n ≃ W) (G : Facts U Unit Empty W) (z : Fin (m+1) → W)

variable [PagePlan]

noncomputable def issueTest :=
  mountTest v G z (guardQuestion (numericLayout L) R S a) (testNumbers U)
    (guardFront R S a (numericLayout L))

noncomputable def issueBank (i : ℕ) : RowBank (UniversalSchedule a i) (m+1) :=
  let F := UniversalSchedule a i
  mountBank v G z (rowFeed F R S (numericLayout L)) (windowNumbers U F)

noncomputable def issueTime (i : ℕ) :=
  let F := UniversalSchedule a i
  mountTime v G z (rowFeed F R S (numericLayout L)) (windowNumbers U F)

noncomputable def issueResult (i : ℕ) : RackOutput a (m+1) :=
  let F := UniversalSchedule a i
  let q := paidRows F (issueBank a R S v G z i)
  ⟨i+1,rackRows F 0 q⟩

/-- Array visits for the address scans and the fixed fields of a
complete file. The multiplier allows one column for every label. -/
noncomputable def issueFinish (i : ℕ) :=
  let F := UniversalSchedule a i
  let q := paidRows F (issueBank a R S v G z i)
  ((labelList F).length + 8) * (addressVisits F 0 q + 1)

noncomputable def issueWork (i t : ℕ) :=
  let F := UniversalSchedule a i
  let q := paidRows F (issueBank a R S v G z i)
  (t + issueTime a R S v G z i + hitWork F 0 q) + issueFinish a R S v G z i

/-- The loop obtains its stopping index from the actual guards. The
direct interpreter, the class and the size bound are absent. -/
def Fired (r : RackOutput a (m+1)) (work : ℕ) :=
  ∃ i t, GuardRun (issueTest a R S v G z) 0 t i ∧
    r = issueResult a R S v G z i ∧ work = issueWork a R S v G z i t

theorem fire_unique {r s : RackOutput a (m+1)} {d e : ℕ}
    (h : Fired a R S v G z r d) (j : Fired a R S v G z s e) : r = s ∧ d = e := by
  obtain ⟨i,t,x,rfl,rfl⟩ := h
  obtain ⟨l,u,y,rfl,rfl⟩ := j
  obtain ⟨rfl,rfl⟩ := guard_unique x y
  exact ⟨rfl,rfl⟩

def IssueEvidence (D : InputFamily L (m+1)) (i t : ℕ) :=
  let F := UniversalSchedule a i
  let q := issueBank a R S v G z i
  let d := issueTime a R S v G z i
  FirstPass (UniversalSchedule a) (inputFamily D) i ∧
    (∀ j ≤ i, FrontTrace R S a (numericLayout L) j) ∧
    GuardRun (issueTest a R S v G z) 0 t i ∧
    SharesSearch G z (guardQuestion (numericLayout L) R S a) (testNumbers U)
      (guardFront R S a (numericLayout L)) (rowFeed F R S (numericLayout L))
      (windowNumbers U F) i q d t ∧
    RowLedger F (shelfIndex L) (issueTape D) 0 q i (hitWork F 0 (paidRows F q))

theorem issue_result (D : InputFamily L (m+1)) (i t : ℕ)
    (h : IssueEvidence a R S v G z D i t) :
    Represents a D (issueResult a R S v G z i) := by
  obtain ⟨first,_,_,_,_,_,_,_,ports,_⟩ := h
  have e : tapeModel (shelfIndex L) (issueTape D) 0 = inputFamily D := load_correct _ 0 D
  rw [e] at ports
  exact ⟨.inr ⟨⟨0⟩,i,first,rfl⟩,compose_ports (rack_rows _ _ _) ports⟩

end SparseFO
