module
public import SparseFO.AddressTape

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    {m w : ℕ}

def wireSearch (s : SymbolSet L) (b : FieldBit m s.1) :=
  locateTrack (keyTrack (serialKey ⟨s,b⟩)) (((serialDirectory L m).map serialKey).map keyTrack)

def wiredPos (s : SymbolSet L) (b : FieldBit m s.1) := (wireSearch s b).1

theorem wired_pos (s : SymbolSet L) (b : FieldBit m s.1) :
    (serialDirectory L m)[wiredPos s b]? = some ⟨s,b⟩ ∧
    wiredPos s b < (serialDirectory L m).length := by
  have t : wiredPos s b = serialPos s b :=
    (locate_track (serialKey ⟨s,b⟩) ((serialDirectory L m).map serialKey)).1
  rw [t]
  exact serial_pos s b

def wireReader (b : InputBit L m) := findField b.1 b.2 (letters L)

def serialTape (L : ℕ → Type) [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    (m : ℕ) (s : List Bool) :=
  (serialDirectory L m).map fun b =>
    (cursorRun (readCursor (cursorWords (wireReader b))) s).1

def serialInput (D : InputFamily L m) := tapeContents (serialTape L m (sourceBits D))

theorem wired_read (D : InputFamily L m) (s : SymbolSet L) (b : FieldBit m s.1) :
    serialInput D (wiredPos s b) = fieldBits (D s) b := by
  rw [serialInput,tapeContents,serialTape,List.getElem?_map,(wired_pos s b).1,
    Option.map_some,Option.getD_some,read_cursor]
  exact find_field D _ _ _ ((letters_once L).2 _)

def serialReading (L : ℕ → Type) [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    (m : ℕ) (s : List Bool) :=
  ((serialDirectory L m).map fun b => cursorSteps (wireReader b) s).sum

theorem serial_reading (a : Fits L w) (m : ℕ) (s : List Bool) :
    serialReading L m s ≤ (readerPlan L w).atSize m := by
  refine (list_ceiling _ _ _ (fun b => ?_)).trans
    (loops_times (serial_length a m) (le_refl _))
  apply (cursor_steps _ _).trans
  apply loops_times (loops_fixed _ _)
  unfold wireReader
  simpa only [letters,List.length_ofFn] using directory_capacity a b.1 b.2 (letters L)

end SparseFO
