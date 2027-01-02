module
public import SparseFO.GeneratedHosts

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Encodable (Σ n, L n)] [Fintype (PositiveSymbols L)]
    [Encodable (PositiveSymbols L)] (c : SymbolIndex L) {w : ℕ} (a : Fits L w)
    {m : ℕ} (H : FiniteTable (Fin m))

abbrev SelectedScheme := UniversalSchedule a (DirectIndex c a H)
abbrev selectedLayout := generatedLayout (SelectedScheme c a H)
abbrev selectedRows := (indexedCandidates (SelectedScheme c a H) m).2
abbrev DirectGraph := generatedBits c H (selectedLayout c a H) (selectedRows c a H)
abbrev DirectPoint := generatedPoint c H (selectedLayout c a H) (selectedRows c a H)

theorem generated_run (h : LadderBook L) (k : ℕ)
    (all : ∀ X D, Gamma h X D → PassesAt (UniversalSchedule a) D k)
    (mem : Gamma h _ (SuppliedData c H)) (r : ℕ) :
    let S := UniversalSchedule a
    let T := DirectGraph c a H
    let F := GraphHost (ReadBits T)
    ∃ le : DirectIndex c a H ≤ k,
      CorrectGraph (FlagHost (S := fun j : Fin (k+2) => SchemeColors (WithEmpty S j))
        ⟨DirectIndex c a H + 1,by omega⟩ F Vertex.marker)
        (SharedReader (WithEmpty S) (k+1)) (SuppliedData c H) (DirectPoint c a H) ∧
      Simple (F.binary ()) ∧ ¬ CliqueMinor (F.binary ()) r (ShallowLimit c h a r k) ∧
      (∀ u x, MarkBit T u x = true ↔ F.unary u x) ∧
      (∀ x y, EdgeBit T x y = true ↔ F.binary () x y) := by
  have p := (direct_index c a H).1
  have le := p.2 k (all _ _ mem)
  obtain ⟨u,v,t,x,y⟩ := generated_host c H (selectedLayout c a H) (selectedRows c a H)
    ((local_ok _ _).mp p.1) (shallow_valid c h a r k mem le p.1)
  let S := UniversalSchedule a
  let i : Fin (k+2) := ⟨DirectIndex c a H+1,by omega⟩
  refine ⟨le,?_,v,t,x,y⟩
  exact guarded_reader (S := fun j : Fin (k+2) => SchemeColors (WithEmpty S j))
    (List.finRange (k+2)) i (List.mem_finRange i) (GraphHost (ReadBits (DirectGraph c a H)))
    Vertex.marker (fun j => LocalReader (WithEmpty S j).desc) u

theorem class_run [Finite (L 0)] {K : Structures L} (fin : ∀ X D, K X D → Finite X)
    (low : HalfStable K) :
    ∃ (h : LadderBook L) (k : ℕ), CommonDecoder (UniversalSchedule a) k K ∧
    (∀ f : L 0 → Bool, ∀ r, let M := GraphHost (ReadBits (noRows (UniversalSchedule a 0) f))
      CorrectGraph (FlagHost (S := fun i : Fin (k+2) => SchemeColors
        (WithEmpty (UniversalSchedule a) i)) 0 M Vertex.marker)
        (SharedReader (WithEmpty (UniversalSchedule a)) (k+1)) (emptyInput f) Empty.elim ∧
      Simple (M.binary ()) ∧ ¬ CliqueMinor (M.binary ()) r 2) ∧
    ∀ m (H : FiniteTable (Fin m)), K _ (SuppliedData c H) → ∀ r,
      let S := UniversalSchedule a
      let T := DirectGraph c a H
      let F := GraphHost (ReadBits T)
      ∃ le : DirectIndex c a H ≤ k,
        CorrectGraph (FlagHost (S := fun j : Fin (k+2) => SchemeColors (WithEmpty S j))
          ⟨DirectIndex c a H+1,by omega⟩ F Vertex.marker)
          (SharedReader (WithEmpty S) (k+1)) (SuppliedData c H) (DirectPoint c a H) ∧
        Simple (F.binary ()) ∧ ¬ CliqueMinor (F.binary ()) r (ShallowLimit c h a r k) ∧
        (∀ u x, MarkBit T u x = true ↔ F.unary u x) ∧
        (∀ x y, EdgeBit T x y = true ↔ F.binary () x y) := by
  obtain ⟨h,sub⟩ := stable_envelope (half_to_bounds fin low)
  have all := cutoff_valid c h a
  exact ⟨h,Cutoff c h a,common_decoder all (fun _ _ m n => sub _ _ n m),
    generated_empty _ _,fun _ H m => generated_run c a H h _ all (sub _ _ ⟨H.point⟩ m)⟩

end SparseFO
