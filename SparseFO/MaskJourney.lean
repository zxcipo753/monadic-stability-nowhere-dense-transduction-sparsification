module
public import SparseFO.TrailMarks

@[expose] public section
open Function Finset
namespace SparseFO
variable {n l k r : ℕ} {S : Finset (Fin n)} {g : BitStore} {E : Fin n → Fin n → Prop}

abbrev RecordList := ℕ × List BitStore

def maxHeight (u : List RecordList) := (u.map Prod.fst).foldr max 0

def addCluster (z : BitStore) (u : RecordList) : RecordList := (u.1,z::u.2)

def addNode (d : BitStore) (u : List RecordList) : RecordList :=
  (1+maxHeight u,d::u.flatMap Prod.snd)

def readLive (n : ℕ) (d : BitStore) := (List.finRange n).any fun i => readStore d 0 i.val

/-- The fuel is the initial graph size. Neither a sparsity parameter
nor the depth used to select the formula is supplied. -/
def walkMasks (g : BitStore) (r : ℕ) :
    ℕ → {l : ℕ} → TrailStack n l → BitStore → RecordList
  | 0,_,_,_ => (0,[])
  | k+1,_,F,d =>
    if readLive n d then
      let a := (siteCode (3*r)).eval n g d
      let B := traceBlocks n g d r
      addNode d (B.map fun v =>
        match v.head? with
        | none => (0,[])
        | some x =>
          let D := bitRow (clusterBit a r v)
          let G := Fin.lastCases (motive := fun _ => Footprint n) ⟨x,a⟩ F
          addCluster D (walkMasks g r k G (keepBits F a r v)))
    else (0,[])

theorem read_live (S : Finset (Fin n)) : readLive n (maskWord S) = true ↔ S.Nonempty := by
  simp [readLive,maskWord,readStore,rowRead,Finset.Nonempty]

theorem max_height {m : ℕ} (u : Fin m → RecordList) :
    maxHeight ((List.finRange m).map u) = univ.sup (fun i => (u i).1) := by
  have f (l : List (Fin m)) :
      maxHeight (l.map u) = l.toFinset.sup (fun i => (u i).1) := by
    induction l with
    | nil => simp [maxHeight]
    | cons i l ih =>
      change max (u i).1 (maxHeight (l.map u)) = _
      rw [ih,List.toFinset_cons,Finset.sup_insert]
  have t : (List.finRange m).toFinset = univ := by ext; simp
  rw [f,t]

theorem walk_masks {Q : ℕ} (e : ShowsGraph g E) (s : Simple E)
    (H : PrefixRun E (3*Radius Q) l S) (F : TrailStack n l)
    (u : TracksTrail g H F) (size : S.card ≤ k) :
    walkMasks g (Radius Q) k F (maskWord S) =
      (rankDepth s H,(visitMasks s Q k H).map maskWord) := by
  classical
  induction k generalizing l S with
  | zero =>
    have z := card_eq_zero.mp (Nat.eq_zero_of_le_zero size)
    subst S
    rw [walkMasks,rankDepth,ite_eq_right Finset.not_nonempty_empty,visitMasks]; rfl
  | succ k ih =>
    rw [walkMasks,rankDepth,visitMasks]
    simp only [read_live]
    split
    next m =>
      let A := rankLayout E S (Radius Q)
      rw [trace_blocks e,plain_blocks,List.map_map]
      have branch (i : BlockId A) :=
        ih _ _ (push_tracks s u A i) (by have := rank_decrease H A i; omega)
      have row (i : BlockId A) :
          bitRow (clusterBit ((siteCode (3*Radius Q)).eval n g (maskWord S)) (Radius Q)
            ((A.blocks.get i).map Subtype.val)) = maskWord (ClusterPiece A i) :=
        bit_row (cluster_bit e A i)
      unfold A at branch row
      simp only [plain_head,keep_bits e u,row,branch,addNode,max_height,addCluster,
        List.map_cons,List.map_flatMap,List.flatMap_map,comp_def]
    rfl

def graphWalk (n : ℕ) (g : BitStore) (r : ℕ) :=
  walkMasks g r n (l := 0) (n := n) Fin.elim0 (bitRow fun _ : Fin n => true)

theorem graph_walk {Q : ℕ} (e : ShowsGraph g E) (s : Simple E) :
    let H := FreshRun E (3*Radius Q) univ
    graphWalk n g (Radius Q) = (rankDepth s H,(visitMasks s Q n H).map maskWord) := by
  have v : bitRow (fun _ : Fin n => true) = maskWord univ := bit_row (by simp)
  rw [graphWalk,v]
  exact walk_masks e s _ _ (fun i => i.elim0) (by simp)

end SparseFO
