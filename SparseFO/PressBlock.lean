module
public import SparseFO.PressMasks
public import SparseFO.PressRows

@[expose] public section
open Function Finset
namespace SparseFO


variable {n l Q b k : ℕ}

structure BlockImage (n : ℕ) where
  cluster : BitStore
  child : BitStore
  removed : Array (Fin n)
  site : SiteData n

def BlockImage.pin (z : BlockImage n) (x : Fin n) (i : Fin k) :=
  (z.removed[i.val]?.or z.removed[0]?).getD x

def BlockImage.data (z : BlockImage n) (g : BitStore) (x : Fin n) (k : ℕ) : BlockData n k :=
  ⟨readSet n z.cluster,readSet n z.child,z.pin x,fun i j => readStore g i.val j.val,z.site.bit⟩

def drawBlock (g : BitStore) (F : TrailStack n l) (a : SiteData n) (r b : ℕ)
    (v : List (Fin n)) : Press n (BlockImage n) :=
  (printMask (nearJob a r v)).thenDo fun c =>
    (printMask (markJob F a r v false)).thenDo fun t =>
      (selectNames (markJob F a r v true) (List.finRange n)).thenDo fun p =>
        (readOp (.site g c (siteCode b))).thenDo fun s =>
          deposit ⟨c,t,p.toArray,s⟩

def blockImage (g : BitStore) (F : TrailStack n l) (a : SiteData n) (r b : ℕ)
    (v : List (Fin n)) : BlockImage n :=
  let c := bitRow (clusterBit a r v)
  ⟨c,keepBits F a r v,((List.finRange n).filter (droppedBits F a r v)).toArray,
    (siteCode b).eval n g c⟩

theorem image_stage (x : Fin n) (g : BitStore) (F : TrailStack n l) (a : SiteData n)
    (v : List (Fin n)) :
    (blockImage g F a (Radius Q) b v).data g x (dropSlots Q l) = stageBlock g F x Q b a v := rfl

def clusterReads (g : BitStore) (a : SiteData n) (r b : ℕ) (v : List (Fin n)) :=
  (siteCode b).steps n g (bitRow (clusterBit a r v))+1

theorem draw_image (g : BitStore) (F : TrailStack n l) (a : SiteData n) (r b : ℕ)
    (v : List (Fin n)) (h : ShortStack F r) :
    (drawBlock g F a r b v).out = blockImage g F a r b v ∧
    (drawBlock g F a r b v).cost + 1 ≤
      clusterReads g a r b v + 3*(memberScans n v + historyScans n l r) := by
  have c := print_mask (nearJob a r v) (clusterBit a r v) (c := markLimit l r v.length)
    fun x => ⟨(near_job a r v x).1,by rw [(near_job _ _ _ _).2,markLimit]; omega⟩
  have t := print_mask (markJob F a r v false) _ (fun i => mark_job F a r v false i h)
  have d := select_names (markJob F a r v true) (List.finRange n)
  have z := linear_visits (List.finRange n) (fun i => (markJob F a r v true i).cost+1)
    (markLimit l r v.length+1) (fun i => Nat.succ_le_succ (mark_job F a r v true i h).2)
  rw [List.length_finRange] at z
  refine ⟨?_,?_⟩
  · simp only [drawBlock,press_result,c.1,t.1,d.1,fun i => (mark_job F a r v true i h).1,
      op_read,PressOp.read,put_read]
    rfl
  simp only [drawBlock,press_cost,c.1,op_cost,PressOp.price,put_cost,clusterReads]
  have := mask_limit n l r v
  have w := c.2
  have u := t.2
  rw [d.2]
  omega

end SparseFO
