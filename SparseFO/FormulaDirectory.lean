module
public import SparseFO.WiredHeads

@[expose] public section
open Function Finset
namespace SparseFO
open Encodable
variable {L : ℕ → Type} (G : SchemeData L) [SchemeWiring G] [Encodable (L 0)]

def symbolList (I : Type) [Encodable I] [Fintype I] : List I :=
  (List.finRange (Fintype.card I)).map fintypeEquivFin.symm

theorem symbol_list {I : Type} [Encodable I] [Fintype I] (i : I) : i ∈ symbolList I :=
  List.mem_map.mpr ⟨fintypeEquivFin i,List.mem_finRange _,by simp⟩

def codeCell : OutputCell G → ℕ × FieldAddress
  | .live i => (0,some (encode i,none))
  | .same i j => (1,some (encode i,some (encode j,0)))
  | .mark i j => (2,some (encode i,some (encode j,0)))
  | .edge i j b => (3,some (encode i,some (encode j,encode b)))
  | .truth r => (4,some (encode r,none))

def cellTrack (z : OutputCell G) := keyTrack (codeCell G z)

theorem cell_track : Injective (cellTrack G) := by
  intro i j e
  have t := tracks_injective e
  cases i <;> cases j <;> simp [codeCell,encode_injective.eq_iff] at t ⊢ <;> tauto

variable [Fintype (L 0)]

def cellDirectory : List (OutputCell G) :=
  let l := symbolList G.tags
  l.map Cell.live ++
    l.flatMap (fun i => l.map (Cell.same i)) ++
    l.flatMap (fun i => (symbolList (G.tags ⊕ G.marks)).map (Cell.mark i)) ++
    l.flatMap (fun i => l.flatMap fun j => (symbolList G.labels).map (Cell.edge i j)) ++
    (symbolList (L 0)).map Cell.truth

theorem cell_directory (z : OutputCell G) : z ∈ cellDirectory G := by
  cases z <;> simp [cellDirectory,symbol_list]

end SparseFO
