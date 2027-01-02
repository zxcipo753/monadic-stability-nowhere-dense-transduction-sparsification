module
public import SparseFO.TrailReads

@[expose] public section
open Function Finset
namespace SparseFO
variable {n l r : ℕ} {S : Finset (Fin n)} {g : BitStore} {E : Fin n → Fin n → Prop}

def clusterBit (d : SiteData n) (r : ℕ) (a : List (Fin n)) (x : Fin n) :=
  a.any fun v => d.bit r v x

theorem near_piece (A : Layout E r S) (i : BlockId A) (y : Fin n) :
    y ∈ ClusterPiece A i ↔ ∃ x ∈ A.blocks.get i, Within E (· ∈ S) x.val r y := by
  classical
  let _ : DecidableEq (Fin n) := fun _ _ => Classical.propDecidable _
  constructor
  · intro h
    obtain ⟨z,u,rfl⟩ := mem_image.mp h
    obtain ⟨x,a,p⟩ := (mem_filter.mp u).2
    have t := project_walk (R := E) Subtype.val (fun _ _ e => Or.inr e) p
    exact ⟨x,a,within_mono t (by rintro _ ⟨v,_,rfl⟩; exact v.property)⟩
  rintro ⟨x,u,t⟩
  let y' : ↥S := ⟨y,within_end t⟩
  exact mem_image.mpr ⟨y',mem_filter.mpr ⟨mem_univ _,x,u,inside_path x y' t⟩,rfl⟩

theorem cluster_bit (e : ShowsGraph g E) (A : Layout E r S) (i : BlockId A) (x : Fin n) :
    clusterBit ((siteCode (3*r)).eval n g (maskWord S)) r
      ((A.blocks.get i).map Subtype.val) x = true ↔ x ∈ ClusterPiece A i := by
  classical
  simp [clusterBit,near_piece,site_value e S (3*r) r (by omega),rank_ball]

structure Footprint (n : ℕ) where
  origin : Fin n
  table : SiteData n

abbrev TrailStack (n l : ℕ) := Fin l → Footprint n

def TracksTrail (g : BitStore) (H : PrefixRun E (3*r) l S) (F : TrailStack n l) :=
  ∀ i, F i = ⟨H.past.c i,(siteCode (3*r)).eval n g (maskWord (earlierSet H i))⟩

def cutBit (F : TrailStack n l) (r : ℕ) (a : List (Fin n)) (x : Fin n) : Bool :=
  match a.head? with
  | none => false
  | some y => x == y || (List.finRange l).any fun i =>
    (trail (F i).table (3*r) y (F i).origin).contains x

variable {H : PrefixRun E (3*r) l S} {F : TrailStack n l}

theorem plain_head (A : Layout E r S) (i : BlockId A) :
    ((A.blocks.get i).map Subtype.val).head? = some (headVertex A i).val := by
  rw [List.head?_map,List.head?_eq_some_head (block_head A.cut _ (List.get_mem _ i)).1]; rfl

theorem cut_bit (e : ShowsGraph g E) (u : TracksTrail g H F) (A : Layout E r S)
    (i : BlockId A) (x : Fin n) :
    cutBit F r ((A.blocks.get i).map Subtype.val) x = true ↔ x ∈ Cleared (rankPaths H A i) := by
  rw [cutBit,plain_head]
  simp [u _,trail_read e _ le_rfl,Cleared,rankPaths,backPath]

def keepBits (F : TrailStack n l) (d : SiteData n) (r : ℕ) (a : List (Fin n)) :=
  bitRow fun x => clusterBit d r a x && !cutBit F r a x

theorem keep_bits (e : ShowsGraph g E) (u : TracksTrail g H F) (A : Layout E r S) (i : BlockId A) :
    keepBits F ((siteCode (3*r)).eval n g (maskWord S)) r ((A.blocks.get i).map Subtype.val) =
      maskWord (NextSet (rankPaths H A i)) := by
  apply bit_row
  intro x
  let _ : DecidableEq (Fin n) := fun _ _ => Classical.propDecidable _
  rw [Bool.and_eq_true,cluster_bit e A,NextSet,mem_sdiff]
  exact and_congr_right fun _ => by simp only [← cut_bit e u A]; simp

theorem push_tracks (s : Simple E) (u : TracksTrail g H F) (A : Layout E r S) (i : BlockId A) :
    TracksTrail g (AdvanceHistory s (rankPaths H A i) (piece_sub A i))
      (Fin.lastCases (motive := fun _ => Footprint n)
        ⟨(headVertex A i).val,(siteCode (3*r)).eval n g (maskWord S)⟩ F) := by
  classical
  intro j
  cases j using Fin.lastCases with
  | last =>
    have h : earlierSet (AdvanceHistory s (rankPaths H A i) (piece_sub A i)) (Fin.last l) = S := by
      ext; simp [earlierSet,AdvanceHistory]
    rw [h,Fin.lastCases_last]
    simp [AdvanceHistory,rankPaths]
  | cast j =>
    have h : earlierSet (AdvanceHistory s (rankPaths H A i) (piece_sub A i))
        j.castSucc = earlierSet H j := by
      ext x
      rw [earlierSet,earlierSet,mem_filter,mem_filter]
      simp only [AdvanceHistory,Fin.lastCases_castSucc]
    rw [h,Fin.lastCases_castSucc,u j]
    simp [AdvanceHistory]

end SparseFO
