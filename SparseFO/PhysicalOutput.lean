module
public import SparseFO.HitAddresses
public import SparseFO.PanelMachine

@[expose] public section
open Function Finset
namespace SparseFO
variable {d m : ℕ} {U B N : Type}

/-- Sparse rows delivered by the window searches, before address
translation. Both endpoints are counters in the original tuple order. -/
structure HitFiles (d : ℕ) (U B N : Type) where
  directory : List ℕ
  colors : U → Fin d → Bool
  outgoing : B → Fin d → List ℕ
  truth : N → Bool

variable (f : HitFiles d U B N) (x : Fin d)

abbrev SlotId := Fin f.directory.length

def sourceIndex (i : SlotId f) :=
  let z := readHit f.directory i
  if h : z < d then (⟨z,h⟩ : Fin d) else x

def sourceLists (b : B) :=
  portVector fun i : SlotId f => f.outgoing b (sourceIndex f x i)

def locatedBits : BitTables U B N (SlotId f) where
  marks a := portVector fun i => f.colors a (sourceIndex f x i)
  edge b :=
    let rows := sourceLists f x b
    let names := portVector (readHit f.directory)
    portVector fun i => portVector fun j => decide (names j ∈ rows i)
  truth := f.truth

def hitPoint (p : Fin m → Fin d) (u : Fin m) : Vertex B (SlotId f) :=
  let i := f.directory.idxOf (p u).val
  if h : i < f.directory.length then .base ⟨i,h⟩ else .marker

variable [Fintype B] [Encodable B] [DecidableEq B]
    (p : Fin m → Fin d) (tags : List (Tag U B N)) (k : ℕ)

def outputHits :=
  writeFile (locatedBits f x) k (List.finRange f.directory.length) tags (hitPoint f p)

theorem output_hits (full : ∀ u, u ∈ tags) :
    ExactFile (GraphHost (ReadBits (locatedBits f x))) k (hitPoint f p)
      (outputHits f x p tags k) :=
  write_file _ _ _ _ _ (List.nodup_finRange _) (List.mem_finRange) full

end SparseFO
