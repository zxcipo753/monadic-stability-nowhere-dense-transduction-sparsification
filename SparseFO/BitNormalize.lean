module
public import SparseFO.CursorWords

@[expose] public section
open Function Finset Encodable
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    {m w : ℕ} (D : InputFamily L m)

def sourceBits := packets D (letters L)

def addressReader (j : Fin (Fintype.card (InputBit L m))) :=
  let i : InputBit L m := fintypeEquivFin.symm j
  findField i.1 i.2 (letters L)

def segmentReader (L : ℕ → Type) [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    (m : ℕ) (l : List Bool) :=
  List.ofFn fun j => (cursorRun (readCursor (cursorWords (addressReader (L := L) (m := m) j))) l).1

def tapeContents (v : List Bool) (i : ℕ) := v[i]?.getD false

def readerCharge (L : ℕ → Type) [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    (m : ℕ) (l : List Bool) :=
  ∑ j, cursorSteps (addressReader (L := L) (m := m) j) l

def readerPlan (L : ℕ → Type) [Fintype (SymbolSet L)] (w : ℕ) :=
  (inputWidth L w).times ((LoopBound.fixed 7).times
    (directoryCapacity w (Fintype.card (SymbolSet L))))

theorem address_reader (j : Fin (Fintype.card (InputBit L m))) :
    (cursorRun (readCursor (cursorWords (addressReader (L := L) (m := m) j))) (sourceBits D)).1 =
      bitInput D j := by
  rw [read_cursor,bitInput,dite_eq_left j.isLt]
  exact find_field D _ _ _ ((letters_once L).2 _)

theorem segment_reader :
    tapeContents (segmentReader L m (sourceBits D)) = bitInput D := by
  funext i
  by_cases h : i < Fintype.card (InputBit L m)
  · rw [tapeContents,List.getElem?_eq_getElem (by simpa [segmentReader] using h)]
    simp only [segmentReader,List.getElem_ofFn,Option.getD_some]
    exact address_reader D ⟨i,h⟩
  rw [tapeContents,List.getElem?_eq_none (by simpa [segmentReader] using not_lt.mp h)]
  rw [bitInput,dite_eq_right h]; rfl

theorem reader_charge (a : Fits L w) (s : List Bool) (m : ℕ) :
    readerCharge L m s ≤ (readerPlan L w).atSize m := by
  unfold readerCharge readerPlan
  refine loop_sum _ ?_ ?_
  · rw [Fintype.card_fin]
    exact bit_width a m
  intro j
  apply (cursor_steps _ _).trans
  apply loops_times (loops_fixed _ _)
  unfold addressReader
  simpa only [letters,List.length_ofFn] using directory_capacity a
    (fintypeEquivFin.symm j : InputBit L m).1 (fintypeEquivFin.symm j : InputBit L m).2 (letters L)

end SparseFO
