module
public import SparseFO.RackLedger

@[expose] public section
open Function Finset
namespace SparseFO

variable [PagePlan]

variable {L : ℕ → Type} [ShelfKeys L] {k m w : ℕ}

def panelLedger (a : Fits L 1) : RackRound a := fun m D q r t =>
  let H := q.2
  let T := rackTags a q.1
  letI := baseInk L T
  letI := baseLabels L T
  ∃ d, RoundLedger a (rackReader a q.1) (smallReader L T) (finSuccEquiv H.size)
    (basePanel D H) (id ∘ Option.map H.point ∘ finSuccEquiv m) D r d ∧
    t = passCells (k := 0) a D q + d

def lowerLedger (a : Fits L (k+2)) (trace : RackLevel k) : RackRound a := fun m D q r t =>
  let H := q.2
  let T := rackTags a q.1
  letI := extensionKeys L T
  let b := lower_fits (T := T) a
  ∃ (u : RackOutput b (H.size+1)) (l d : ℕ),
    trace _ b _ (rackChild D H) u l ∧
    RoundLedger a (rackReader a q.1) (rackReader b u.1) (Equiv.refl _) u.2.graph
      ((u.2.point ∘ (finSuccEquiv H.size).symm) ∘ Option.map H.point ∘ finSuccEquiv m) D r d ∧
    t = passCells a D q + (l+d)

/-- This ledger uses the record counts for the actual input format and
the length of every file at every prefix, including recursive children. -/
def shelfTrace : (k : ℕ) → RackLevel k
  | 0 => fun _ _ a => rackSeries a (panelLedger a)
  | k+1 => fun _ _ a => rackSeries a (lowerLedger a (shelfTrace k))

theorem series_ledger (a : Fits L (k+1)) (step : RackRound a)
    (h : ∀ m D q r t, Represents a (dropFirst D) q → actualRound k a m D q r t →
      ∃ l, step m D q r l ∧ l ≤ t)
    {D : InputFamily L m} {r : RackOutput a m} {t : ℕ}
    (run : rackProgram k L a m D r t) : ∃ l, rackSeries a step m D r l ∧ l ≤ t := by
  induction m generalizing t with
  | zero =>
    rw [program_series] at run
    exact ⟨t,run,le_rfl⟩
  | succ m ih =>
    rw [program_series,rackSeries] at run
    obtain ⟨q,b,d,j,u,rfl⟩ := run
    rw [← program_series] at j
    obtain ⟨c,y,v⟩ := ih j
    obtain ⟨e,i,w⟩ := h _ _ _ _ _ (rack_sound a j) u
    exact ⟨_,⟨q,c,e,y,i,rfl⟩,Nat.add_le_add v w⟩

theorem shelf_trace (a : Fits L (k+1)) {D : InputFamily L m} {r : RackOutput a m} {t : ℕ}
    (run : rackProgram k L a m D r t) : ∃ l, shelfTrace k L a m D r l ∧ l ≤ t := by
  induction k generalizing L m t with
  | zero =>
    rw [shelfTrace]
    refine series_ledger (k := 0) a _ ?_ run
    rintro n E q u b rep ⟨c,f,rfl⟩
    let T := rackTags a q.1
    let _ := baseInk L T
    let _ := baseLabels L T
    have old := rack_read rep
    rw [drop_first] at old
    have new := numeric_binary a (openNext E) q.2.graph q.2.point
    rw [← base_panel _ _ old.1] at new
    have s : Simple ((basePanel E q.2).binary ()) := by
      rw [base_panel E q.2 old.1]
      exact isolate_simple (simple_result a rep)
    obtain ⟨d,y,v⟩ := round_ledger (k := 0) a _ _ _ _ _ old new s f
    exact ⟨_,⟨d,y,rfl⟩,Nat.add_le_add (pass_cells (k := 0) a E q) v⟩
  | succ k ih =>
    rw [shelfTrace]
    refine series_ledger a _ ?_ run
    rintro n E q u b rep ⟨p,l,c,g,f,rfl⟩
    let T := rackTags a q.1
    let _ := extensionKeys L T
    let A := lower_fits (T := T) a
    obtain ⟨s,h,w⟩ := ih A g
    have old := rack_read rep
    rw [drop_first] at old
    have y := rack_sound A g
    have new := child_read old.1 (rack_read y)
    obtain ⟨d,i,v⟩ := round_ledger a _ _ _ _ _ old new (simple_result A y) f
    exact ⟨_,⟨p,s,d,h,i,rfl⟩,Nat.add_le_add (pass_cells a E q) (Nat.add_le_add w v)⟩

end SparseFO
