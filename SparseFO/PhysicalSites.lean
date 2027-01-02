module
public import SparseFO.GraphPreprocessing

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {n l Q b : ℕ} {P : Type} {S : Finset (Fin n)} {g : BitStore}
    {E : Fin n → Fin n → Prop}

def liveSiteReads (n : ℕ) (g d : BitStore) (b : ℕ) :=
  if readLive n d then (siteCode b).steps n g d+1 else 0

theorem live_site_reads (S : Finset (Fin n)) :
    liveSiteReads n g (maskWord S) b = lookupTicks g S b := by
  simp only [liveSiteReads,read_live,lookupTicks]

/-- Count site operations in the order in which the compiler prepares
tables. A split fills all the intact cluster rows before the reply bank. -/
def physicalSites (n : ℕ) (g : BitStore) (b : ℕ) (x₀ : Fin n) :
    {l : ℕ} → {P : Type} → ScanRecipe Q l P → TrailStack n l → BitStore → ℕ
  | _,_,.read _,_,_ => 0
  | _,_,@ScanRecipe.combine _ _ _ _ _ _ src _,F,d =>
    ∑ i, physicalSites n g b x₀ (src i) F d
  | _,_,.any src,F,d => physicalSites n g b x₀ src F d
  | _,_,.around _ src,F,d => liveSiteReads n g d b + physicalSites n g b x₀ src F d
  | _,_,@ScanRecipe.split _ _ _ _ _ _ src sub,F,d =>
    if readLive n d then
      let r := Radius Q
      let a := (siteCode (3*r)).eval n g d
      let B := traceBlocks n g d r
      let w := fun i : Fin B.length => memberList B.toArray i
      (∑ i, ((siteCode b).steps n g (bitRow (clusterBit a r (w i)))+1)) +
        (∑ j, physicalSites n g b x₀ (src j) F d) +
        ∑ i, ∑ z, ∑ t, physicalSites n g b x₀ (sub z t)
          (stepStack g d F x₀ r (w i)) (keepBits F a r (w i))
    else 0

theorem physical_sites (e : ShowsGraph g E) (s : Simple E) (x₀ : Fin n) (r : ScanRecipe Q l P)
    (H : PrefixRun E (3*Radius Q) l S) (F : TrailStack n l) (h : TracksTrail g H F) :
    physicalSites n g b x₀ r F (maskWord S) = scanSites g s b r H := by
  induction r generalizing S with
  | read => rw [physicalSites,scanSites]
  | combine src tab ih => simp only [physicalSites,scanSites,fun i => ih i H F h]
  | any src ih => rw [physicalSites,scanSites,ih H F h]
  | around d src ih => rw [physicalSites,scanSites,live_site_reads,ih H F h]
  | split src sub old child =>
    rw [physicalSites,scanSites]
    simp only [read_live]
    split
    next m =>
      let A := rankLayout E S (Radius Q)
      rw [trace_blocks e]
      have len : (plainBlocks A).length = A.blocks.length := List.length_map _
      unfold A at len
      rw [len]
      refine congrArg₂ Nat.add (congrArg₂ Nat.add ?_ (sum_congr rfl (fun j _ => old j H F h))) ?_
      · apply sum_congr rfl
        intro i _
        rw [member_list A i,bit_row (cluster_bit e A i),lookupTicks,
          ite_eq_left (show (ClusterPiece A i).Nonempty from ⟨_,(head_vertex A i).1⟩)]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro z _
      refine sum_congr (by ext; simp) ?_
      intro t _
      rw [member_list A i,keep_bits e h A i]
      exact child z t _ _ (step_stack s h x₀ A i)
    rfl

def siteTraffic (n : ℕ) (g : BitStore) {k : ℕ} (p : GraphQuestion P k) :=
  if t : 0 < n then
    let d := readDepth n g p
    physicalSites n g (fieldSize p d) ⟨0,t⟩ ((emitQuestion p).2 d)
      Fin.elim0 (bitRow fun _ : Fin n => true)
  else 0

theorem site_traffic {k : ℕ} (e : ShowsGraph g E) (s : Simple E) (p : GraphQuestion P k) :
    siteTraffic n g p = graphStores p s g := by
  have z : bitRow (fun _ : Fin n => true) = maskWord univ := bit_row (by simp)
  rw [siteTraffic,graphStores,read_depth e s p]
  split
  next t =>
    simp only [fieldSize,count_recipe,z,requestedRadius,callWidth,Nat.add_zero]
    exact physical_sites e s _ _ _ _ (fun i => i.elim0)
  rfl

end
end SparseFO
