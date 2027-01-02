module
public import SparseFO.TrailRouting
public import SparseFO.MaskJourney
public import SparseFO.ArrayScan

@[expose] public section
open Function Finset
namespace SparseFO
variable {n l k r b Q : ℕ} {S : Finset (Fin n)} {g : BitStore} {E : Fin n → Fin n → Prop}

def readSet (n : ℕ) (d : BitStore) :=
  (pickNames (MaskOp.eval n d (.read 0))).toFinset

theorem read_set (S : Finset (Fin n)) : readSet n (maskWord S) = S := by
  simp [readSet,picked_names (mask_word S)]

def blockFile (g d : BitStore) (F : TrailStack n l) (x₀ : Fin n)
    (Q b : ℕ) (v : List (Fin n)) : BlockData n (dropSlots Q l) :=
  let r := Radius Q
  let a := (siteCode (3*r)).eval n g d
  let c := bitRow (clusterBit a r v)
  let t := keepBits F a r v
  let z := ((List.finRange n).filter (droppedBits F a r v)).toArray
  let names := fun i : Fin (dropSlots Q l) => z[i.val]?.or z[0]?
  ⟨readSet n c,readSet n t,fun i => (names i).getD x₀,
    fun x y => readStore g x.val y.val,((siteCode b).eval n g c).bit⟩

def stepStack (g d : BitStore) (F : TrailStack n l) (x₀ : Fin n) (r : ℕ)
    (v : List (Fin n)) : TrailStack n (l+1) :=
  Fin.lastCases (motive := fun _ => Footprint n)
    ⟨v.headD x₀,(siteCode (3*r)).eval n g d⟩ F

def holeNumber (g d : BitStore) (F : TrailStack n l) (Q : ℕ)
    (v : List (Fin n)) (x : Fin n) :=
  let r := Radius Q
  let a := (siteCode (3*r)).eval n g d
  pinPosition (dropSlots Q l) (pinName (droppedBits F a r v)) x

def memberList (B : Array (List (Fin n))) (i : Fin k) : List (Fin n) :=
  B[i.val]?.getD []

theorem member_list (A : Layout E r S) (i : BlockId A) :
    memberList (plainBlocks A).toArray i = (A.blocks.get i).map Subtype.val := by
  simp [memberList,plainBlocks,i.isLt]

theorem live_blocks (A : Layout E r S) (m : S.Nonempty) : 0 < A.blocks.length := by
  obtain ⟨x,t⟩ := m
  exact Nat.zero_lt_of_lt (blockOwner A ⟨x,t⟩ x).isLt

variable {H : PrefixRun E (3*Radius Q) l S} {F : TrailStack n l}

theorem block_file (e : ShowsGraph g E) (h : TracksTrail g H F) (x₀ : Fin n)
    (A : Layout E (Radius Q) S) (b : ℕ) (i : BlockId A) :
    blockFile g (maskWord S) F x₀ Q b ((A.blocks.get i).map Subtype.val) =
      siteBlock g b (sortedNames (rankPaths H A i)) := by
  classical
  have z : (ClusterPiece A i).Nonempty := ⟨_,(head_vertex A i).1⟩
  have v := bit_row (cluster_bit e A i)
  have t := (dropped_pins e h A i).1
  unfold pinName at t
  simp only [blockFile,siteBlock,v,keep_bits e h A i,read_set,t,
    Option.getD_some,siteBall,ite_eq_left z]

theorem hole_number (e : ShowsGraph g E) (h : TracksTrail g H F)
    (A : Layout E (Radius Q) S) (i : BlockId A) (x : Fin n) :
    holeNumber g (maskWord S) F Q ((A.blocks.get i).map Subtype.val) x =
      firstGone (sortedNames (rankPaths H A i)) x := (dropped_pins e h A i).2 x

theorem step_stack (s : Simple E) (h : TracksTrail g H F) (x₀ : Fin n)
    (A : Layout E (Radius Q) S) (i : BlockId A) :
    TracksTrail g (AdvanceHistory s (rankPaths H A i) (piece_sub A i))
      (stepStack g (maskWord S) F x₀ (Radius Q) ((A.blocks.get i).map Subtype.val)) := by
  simp only [stepStack,List.headD_eq_head?_getD,plain_head,Option.getD_some]
  exact push_tracks s h A i

end SparseFO
