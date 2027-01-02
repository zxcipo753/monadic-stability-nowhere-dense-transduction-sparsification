module
public import SparseFO.ProgramProducer

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] {m w : ℕ}

def shelfEntry (b : InputBit L m) :=
  (keyTrack (serialKey b),cursorWords (wireReader b))

def readerShelf (L : ℕ → Type) [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] (m : ℕ) :=
  (serialDirectory L m).map shelfEntry

def fromShelf (l : List (List Bool × List Bool)) (s : List Bool) :=
  l.map fun b => (cursorRun (readCursor b.2) s).1

theorem shelf_input (L : ℕ → Type) [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    (m : ℕ) (s : List Bool) :
    fromShelf (readerShelf L m) s = serialTape L m s := by
  rw [fromShelf,readerShelf,List.map_map]; rfl

theorem shelf_search (s : SymbolSet L) (b : FieldBit m s.1) :
    wireSearch s b = locateTrack (keyTrack (serialKey ⟨s,b⟩))
      ((readerShelf L m).map Prod.fst) := by
  rw [wireSearch,readerShelf,List.map_map,List.map_map]; rfl

def recordLoad (b : InputBit L m) :=
  let t := shelfEntry b
  t.1.length + t.2.length + 2

def inputSetup (c : SymbolIndex L) (m : ℕ) :=
  ((serialDirectory L m).map recordLoad).sum + tapeSpace (keyLines c (inputKeys L m)) +
    (inputKeys L m).length * ((univ.sup (fun z : SymbolSet L => z.1) + 1) *
      digitPrice ((serialDirectory L m).length + m))

def inputSetupPlan (c : SymbolIndex L) (w : ℕ) :=
  let t := inputWidth L w
  let d := (LoopBound.fixed 2).times (directoryCapacity w (Fintype.card (SymbolSet L)))
  let p := t.times (((trackLimit L w).plus d).plus (.fixed 2))
  let q := (LoopBound.fixed (w+2)).times (digitPriceBound (t.plus linearSlot))
  (p.plus (recordsBound c w)).plus ((recordsCount L w).times q)

theorem input_setup (c : SymbolIndex L) (a : Fits L w) (m : ℕ) :
    inputSetup c m ≤ (inputSetupPlan c w).atSize m := by
  have n := serial_length a m
  have b : (univ.sup fun z : SymbolSet L => z.1) ≤ w+1 :=
    Finset.sup_le (fun z _ => letter_width a z)
  refine loops_plus (loops_plus ?_ (key_lines c a m)) (loops_times (keys_bound a m)
    (loops_times ((Nat.succ_le_succ b).trans (loops_fixed _ _))
      (digit_price (loops_plus n ((Nat.le_succ _).trans (linear_slot _))))))
  refine (list_ceiling _ _ _ (fun i => ?_)).trans (loops_times n le_rfl)
  have e := directory_capacity a i.1 i.2 (letters L)
  rw [show (letters L).length = Fintype.card (SymbolSet L) by rw [letters,List.length_ofFn]] at e
  simp only [recordLoad,shelfEntry,wireReader,cursor_words]
  exact loops_plus (loops_plus (track_length a i) (loops_times (loops_fixed _ _) e))
    (loops_fixed _ _)

end SparseFO
