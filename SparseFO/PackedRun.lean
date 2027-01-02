module
public import SparseFO.PackedExclusion

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} [Fintype (L 0)] [Finite (PositiveSymbols L)] (c : SymbolIndex L)
    (S : ℕ → SchemeData L) (k : ℕ) (i : Fin (k+1))
    (p : ∀ j : Fin (k+1), LayoutCode (S j).slots)

def FlagCount := Nat.card (IndexPalette (fun j : Fin (k+1) => SchemeColors (S j)))

def ProgramBudget (F : SchemeData L) (layout : LayoutCode F.slots) (u : ℕ) :=
  let _ := Fintype.ofFinite F.tags
  let _ := Fintype.ofFinite F.slots
  let _ := Fintype.ofFinite F.marks
  let _ := Fintype.ofFinite F.labels
  RenderBudget F.slots (RenderCode F.desc c layout) u

def SearchBudget : LoopBound :=
  ⟨PrefixWeight (SearchCode c S) (k+1),PrefixDepth (SearchCode c S) (k+1)⟩

def ScanRenderBudget := (SearchBudget c S k).plus (LoopBound.join fun j : Fin (k+1) =>
  ProgramBudget c (S j) (p j) (FlagCount S k))

variable {X : Type} [DecidableEq X] (H : FiniteTable X) {n : ℕ}
    (e : CandidateOrder (S i).tags (S i).slots X n)

def ScanRenderVisits :=
  let _ := Fintype.ofFinite (S i).tags
  let _ := Fintype.ofFinite (S i).slots
  let _ := Fintype.ofFinite (S i).marks
  let _ := Fintype.ofFinite (S i).labels
  PrefixWork H (SearchCode c S) (k+1) +
    RenderVisits H (p i) (RenderCode (S i).desc c (p i)) e (FlagCount S k)

theorem scan_render_cost :
    ScanRenderVisits c S k i p H e ≤ (ScanRenderBudget c S k p).atSize H.data.length := by
  let _ := Fintype.ofFinite (S i).tags
  let _ := Fintype.ofFinite (S i).slots
  let _ := Fintype.ofFinite (S i).marks
  let _ := Fintype.ofFinite (S i).labels
  exact loops_plus (a := SearchBudget c S k) (prefix_cost _ _ _) (loops_join
    (fun j : Fin (k+1) => ProgramBudget c (S j) (p j) (FlagCount S k)) i
    (render_work H (p i) (RenderCode (S i).desc c (p i)) e _))

abbrev FlaggedRows := FlagHost (S := fun j : Fin (k+1) => SchemeColors (S j)) i
  (GraphHost (PackedFacts (S i).desc c H (p i) e)) Vertex.marker

omit [Fintype (L 0)] in
theorem flagged_correct (pass : PassesAt S (SuppliedData c H) i) :
    CorrectGraph (FlaggedRows c S k i p H e) (SharedReader S k) (SuppliedData c H)
      (Vertex.base ∘ DesignatedRow (S i).desc c H (p i) e) :=
  guarded_reader (S := fun j : Fin (k+1) => SchemeColors (S j)) _ i (List.mem_finRange i)
    _ _ (fun j => LocalReader (S j).desc)
    (packed_correct (S i).desc c H (p i) e ((local_ok _ _).mp pass))

end
end SparseFO
