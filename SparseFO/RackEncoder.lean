module
public import SparseFO.RackDriver

@[expose] public section
open Function Finset
namespace SparseFO

variable {m b k : ℕ} {L : ℕ → Type} [ShelfKeys L] (a : Fits L (k+2))
    (σ : MaskDeck b) (ok : AlignedMasks σ)

def upperDrive (le : k+3 ≤ b)
    (lower : ∀ (L : ℕ → Type) [ShelfKeys L] (a : Fits L (k+1)), RackDriver a)
    (D : InputFamily L (m+1)) (q : RackOutput a m)
    (term : ∃ r t, childRound a (rackProgram k) m D q r t) :
    {r // ∃ t, childRound a (rackProgram k) m D q r t} := by
  let T := rackTags a q.1
  let _ := extensionKeys L T
  let A := lower_fits (T := T) a
  let child := lower _ A _ (readBuffered σ D q.2)
  let u := child.val
  have ran : ∃ t, rackProgram k _ A _ (rackChild D q.2) u t := by
    rw [← read_child ok a le,← read_buffered]
    exact child.property
  have simpG : Simple (u.2.graph.binary ()) := by
    obtain ⟨t,h⟩ := ran
    exact simple_result A (rack_sound A h)
  let z := ((u.2.point ∘ (finSuccEquiv q.2.size).symm) ∘ Option.map q.2.point ∘ finSuccEquiv m)
  have v := returned_view u.2 z simpG
  let R := rackReader a q.1
  let S := rackReader A u.1
  let out := completeView a R S _ (view_simple v) σ ok le v (by
    obtain ⟨r,t,h,l,d,g,f,_⟩ := term
    obtain ⟨b,w⟩ := ran
    obtain ⟨e,_⟩ := rack_unique k _ A _ _ _ _ _ _ g w
    subst h
    exact ⟨r,d,f⟩)
  refine ⟨out.val,?_⟩
  obtain ⟨t,h⟩ := ran
  obtain ⟨d,f⟩ := out.property
  exact ⟨_,u,t,d,h,f,rfl⟩

section
variable [PagePlan]

def actualRound : (k : ℕ) → {L : ℕ → Type} → [ShelfKeys L] → (a : Fits L (k+1)) → RackRound a
  | 0,_,_,a => bottomRound a
  | k+1,_,_,a => childRound a (rackProgram k)

theorem program_series (a : Fits L (k+1)) :
    rackProgram k L a = rackSeries a (actualRound k a) := by
  cases k <;> rfl

end

abbrev RoundDriver (a : Fits L (k+1)) :=
  ∀ m (D : InputFamily L (m+1)) (q : RackOutput a m), Represents a (dropFirst D) q →
    (∃ r t, actualRound k a m D q r t) → {r // ∃ t, actualRound k a m D q r t}

theorem next_terminates (a : Fits L (k+1)) (D : InputFamily L (m+1)) (q : RackOutput a m)
    (r : ∃ t, rackProgram k L a m (dropFirst D) q t) :
    ∃ u d, actualRound k a m D q u d := by
  obtain ⟨u,d,h,_⟩ := rack_halts a D
  rw [program_series,rackSeries] at h
  obtain ⟨y,l,v,j,next,_⟩ := h
  rw [← program_series] at j
  obtain ⟨t,g⟩ := r
  obtain ⟨rfl,_⟩ := rack_unique k L a _ _ _ _ _ _ g j
  exact ⟨u,v,next⟩

theorem add_round (a : Fits L (k+1)) {D : InputFamily L (m+1)}
    {q : RackOutput a m} {r : RackOutput a (m+1)} {u d : ℕ}
    (h : rackProgram k L a m (dropFirst D) q u) (g : actualRound k a m D q r d) :
    rackProgram k L a (m+1) D r (u+d) := by
  rw [program_series] at h ⊢
  exact ⟨q,u,d,h,g,rfl⟩

def driveSeries (a : Fits L (k+1)) (advance : RoundDriver a) : RackDriver a
  | 0,D => ⟨rackStart a D,by rw [program_series]; exact ⟨_,rfl,rfl⟩⟩
  | m+1,D =>
    let q := driveSeries a advance m (bufferedDrop D)
    have short : ∃ t, rackProgram k L a m (dropFirst D) q.val t := by
      have h := q.property
      exact (congrArg (fun X => ∃ t, rackProgram k L a m X q.val t) (buffered_drop D)).mp h
    have rep : Represents a (dropFirst D) q.val := by
      obtain ⟨t,h⟩ := short
      exact rack_sound a h
    let r := advance m D q.val rep (next_terminates a D q.val short)
    ⟨r.val,by
      obtain ⟨u,h⟩ := short
      obtain ⟨d,g⟩ := r.property
      exact ⟨_,add_round a h g⟩⟩

/-- There is no size cutoff or class input. The two structural recursions
use the arity and the number of still unprocessed elements. The inner
search is the unbounded runUntil loop on the graph answers. -/
def encodeRacks (σ : MaskDeck b) (ok : AlignedMasks σ) :
    (k : ℕ) → k+2 ≤ b → ∀ (L : ℕ → Type) [ShelfKeys L] (a : Fits L (k+1)), RackDriver a
  | 0,le,_,_,a => driveSeries a fun _ => baseDrive a σ ok le
  | k+1,le,_,_,a =>
    driveSeries a fun _ D q _ => upperDrive a σ ok le (encodeRacks σ ok k (by omega)) D q

end SparseFO
