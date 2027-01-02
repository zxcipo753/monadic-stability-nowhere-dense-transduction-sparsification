module
public import SparseFO.TrailMarks
public import SparseFO.OrderedRouting

@[expose] public section
open Function Finset
namespace SparseFO
variable {n k r l Q : ℕ} {S C T : Finset (Fin n)} {g : BitStore} {E : Fin n → Fin n → Prop}

def firstBit (n : ℕ) (p : Fin n → Bool) : Option (Fin n) :=
  ((List.finRange n).filter p)[0]?

theorem bit_indices {p : Fin n → Bool} (h : ∀ i, p i = true ↔ i ∈ S) :
    (List.finRange n).filter p = S.sort (· ≤ ·) := by
  have t : ShowsSet (Vector.ofFn p) S := fun i => by rw [vector_read]; exact h i
  simpa only [pickNames,show (Vector.ofFn p).get = p from funext (fun i => vector_read _ _)]
    using picked_names t

theorem first_bit {p : Fin n → Bool} (h : ∀ i, p i = true ↔ i ∈ S) (m : S.Nonempty) :
    firstBit n p = some (S.min' m) := by
  rw [firstBit,bit_indices h,List.getElem?_eq_getElem (by rw [length_sort]; exact card_pos.mpr m),
    sorted_zero_eq_min']

def pinName (p : Fin n → Bool) (j : Fin k) : Option (Fin n) :=
  let z := ((List.finRange n).filter p).toArray
  z[j.val]?.or z[0]?

theorem pin_name {p : Fin n → Bool} (h : ∀ i, p i = true ↔ i ∈ S)
    (m : S.Nonempty) (j : Fin k) : pinName p j = some (padSorted S m j) := by
  rw [pinName,padSorted]
  simp only [List.getElem?_toArray]
  split
  next u =>
    rw [bit_indices h,List.getElem?_eq_getElem (by rw [length_sort]; exact u),
      coe_orderIsoOfFin_apply,orderEmbOfFin_apply]; rfl
  next u =>
    rw [List.getElem?_eq_none (by rw [bit_indices h,length_sort]; omega)]
    exact first_bit h m

def pinPosition (k : ℕ) (pins : Fin k → Option (Fin n)) (x : Fin n) :=
  firstBit k fun j => pins j == some x

theorem pin_position (d : CutNames C T k) (pins : Fin k → Option (Fin n))
    (h : ∀ j, pins j = some (d.point j)) (x : Fin n) : pinPosition k pins x = firstGone d x := by
  classical
  let s := univ.filter fun i => d.point i = x
  have a : ∀ i, (pins i == some x) = true ↔ i ∈ s := by simp [s,h]
  rw [pinPosition,firstGone]
  split
  next m => exact first_bit a m
  next m =>
    have t : s = ∅ := not_nonempty_iff_eq_empty.mp m
    simp [firstBit,bit_indices a,t]

def droppedBits (F : TrailStack n l) (d : SiteData n) (r : ℕ)
    (a : List (Fin n)) (x : Fin n) := clusterBit d r a x && cutBit F r a x

theorem dropped_pins {H : PrefixRun E (3*Radius Q) l S} {F : TrailStack n l}
    (e : ShowsGraph g E) (u : TracksTrail g H F) (A : Layout E (Radius Q) S) (i : BlockId A) :
    let b := droppedBits F ((siteCode (3*Radius Q)).eval n g (maskWord S)) (Radius Q)
      ((A.blocks.get i).map Subtype.val)
    let f := pinName (k := dropSlots Q l) b
    let d := sortedNames (rankPaths H A i)
    (∀ j, f j = some (d.point j)) ∧ ∀ x, pinPosition (dropSlots Q l) f x = firstGone d x := by
  intro b f d
  have a (x) : b x = true ↔ x ∈ ClusterPiece A i ∩ Cleared (rankPaths H A i) := by
    simp only [b,droppedBits,Bool.and_eq_true,cluster_bit e A,cut_bit e u A,mem_inter]
  have t : ∀ j, f j = some (d.point j) := fun j => pin_name a _ j
  exact ⟨t,pin_position d f t⟩

def ownerIndex (m : ℕ) (B : Array (List (Fin n))) (x : Fin n) :=
  firstBit m fun i => (B[i.val]?.getD []).contains x

def routeIndex (m : ℕ) (d : BitStore) (B : Array (List (Fin n))) (x : Fin n) :=
  let u := fun j : Fin n => readStore d 0 j.val
  let y := if u x then x else (firstBit n u).getD x
  ownerIndex m B y

theorem owner_index (A : Layout E r S) (x : Fin n) (h : x ∈ S) :
    ownerIndex A.blocks.length (plainBlocks A).toArray x =
      some ((owners A x).min' (has_owner A h)) := by
  apply first_bit _ (has_owner A h)
  intro i
  simp [owners,plainBlocks,i.isLt]

theorem route_index (A : Layout E r S) (m : S.Nonempty) (x : Fin n) :
    routeIndex A.blocks.length (maskWord S) (plainBlocks A).toArray x = some (blockOwner A m x) := by
  have h (i : Fin n) : readStore (maskWord S) 0 i.val = true ↔ i ∈ S := by
    simp [readStore,maskWord,rowRead]
  dsimp only [routeIndex,blockOwner]
  rw [first_bit h m]
  by_cases u : x ∈ S
  · rw [ite_eq_left ((h x).mpr u),dite_eq_left u]
    exact owner_index A x u
  rw [ite_eq_right (mt (h x).mp u),dite_eq_right u]
  exact owner_index A _ (min'_mem _ _)

end SparseFO
