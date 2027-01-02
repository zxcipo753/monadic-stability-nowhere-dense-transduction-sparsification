module
public import SparseFO.ScheduleWiring
public import SparseFO.WiredMinors

@[expose] public section
open Function Encodable
namespace SparseFO
variable {L : ℕ → Type} {G : SchemeData L} [d : SchemeWiring G]
    [Encodable (Σ n, L n)] [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    (c : SymbolIndex L) {w : ℕ} (a : Fits L w)

def generatedCheck (c : SymbolIndex L) (G : SchemeData L) [e : SchemeWiring G] :=
  WiredSentence c (wireOK e.data)

def generatedMinor (c : SymbolIndex L) (G : SchemeData L) [e : SchemeWiring G] (r k : ℕ) :=
  WiredSentence (p := BadOrder G.desc r (k+2)) c
    (.conj (wireOK e.data) (wireMinor e.data r (k+2)))

def generatedLayout (G : SchemeData L) [SchemeWiring G] : LayoutCode G.slots :=
  ⟨Fintype.card (G.slots ⊕ G.slots),fintypeEquivFin⟩

def generatedCells (c : SymbolIndex L) (G : SchemeData L) [e : SchemeWiring G]
    (l : LayoutCode G.slots) : OutputCode G.tags G.marks G.labels (L 0) :=
  fun z => WiredCode c (wireCell e.data z) Empty.elim (fun i => (l.pos i).val)

def generatedRules (c : SymbolIndex L) : OracleRules :=
  fun i n => WiredSentence c (wireForbid i (n+1))

def generatedPrefix (c : SymbolIndex L) {w : ℕ} (a : Fits L w) (i : ℕ) :=
  generatedCheck c (UniversalSchedule a i)

variable {X : Type} [DecidableEq X] (H : FiniteTable X)

theorem generated_check (i : ℕ) :
    (CheckCode H (generatedPrefix c a i) []).1 = true ↔
      PassesAt (UniversalSchedule a) (SuppliedData c H) i :=
  (check_code H _ _).trans (wired_sentence c (TableModel H) (wireOK (wireSchedule a i).data))

theorem generated_scan (n : ℕ) :
    TableScan H (generatedPrefix c a) n = TableScan H (SearchCode c (UniversalSchedule a)) n := by
  unfold TableScan
  congr 1
  funext i
  exact Bool.eq_iff_iff.mpr ((generated_check c a H i).trans
    ((check_code H _ _).trans (closed_code c (TableModel H)
      (LocalOK (UniversalSchedule a i).desc))).symm)

omit [Encodable (Σ n, L n)] [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)] in
theorem generated_cell (l : LayoutCode G.slots) {n : ℕ}
    (e : CandidateOrder G.tags G.slots X n) (z : Cell G.tags G.marks G.labels (L 0)) (i j : Fin n) :
    (InspectCell H l (generatedCells c G l) e z i j).1 =
    (InspectCell H l (RenderCode G.desc c l) e z i j).1 := by
  apply Bool.eq_iff_iff.mpr
  refine ((check_code _ _ _).trans ?_).trans (inspect_cell G.desc c H l e z i j).symm
  apply (wired_truth c (TableModel H) (wireCell d.data z) Empty.elim
    (fun k => (l.pos k).val) _ Empty.elim (fun k => k.elim)).trans
  have eq : Lookup H.point (Arguments l (e i).2 (e j).2) ∘ (fun k => (l.pos k).val) =
      Sum.elim (e i).2 (e j).2 := by
    funext k
    simpa [Arguments] using lookup_front H.point (Sum.elim (e i).2 (e j).2 ∘ l.pos.symm)
      [] (l.pos k)
  exact iff_of_eq (congrArg (Interp (SuppliedData c H) (CellTest G.desc z)) eq)

end SparseFO
