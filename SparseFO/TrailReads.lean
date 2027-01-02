module
public import SparseFO.StoredQuestions

@[expose] public section
open Function Finset
namespace SparseFO
variable {n m r b : ℕ} {S : Finset (Fin n)} {g : BitStore} {E : Fin n → Fin n → Prop}

def bitRow (f : Fin n → Bool) : BitStore := #[(List.ofFn f).toArray]

theorem bit_row {f : Fin n → Bool} (h : ∀ i, f i = true ↔ i ∈ S) :
    bitRow f = maskWord S := by
  have e : f = fun i => decide (i ∈ S) :=
    funext fun i => Bool.eq_iff_iff.mpr ((h i).trans decide_eq_true_iff.symm)
  rw [bitRow,maskWord,e,List.ofFn_eq_map]

/-- Recover a path in the original vertex numbering. Missing endpoints
and missing entries in a predecessor row both give the empty list. -/
def trail (d : SiteData n) (r : ℕ) (x y : Fin n) : List (Fin n) :=
  let i := d.index.get x
  let j := d.index.get y
  if i < d.size ∧ j < d.size then
    ((routeTable d.paths r i j).getD []).filterMap fun k => d.names[k.val]?
  else []

theorem trail_map (l : List (Fin S.card)) :
    l.filterMap (fun k => (forwardNames (MaskOp.eval n (maskWord S) (.read 0)))[k.val]?) =
      l.map (fun k => (rankNumbers S k).val) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.filterMap_cons,forward_names (mask_word S),List.map_cons,← ih]

theorem trail_read (e : ShowsGraph g E) (S : Finset (Fin n)) (u : r ≤ b) (x y z : Fin n) :
    z ∈ trail ((siteCode b).eval n g (maskWord S)) r x y ↔ z ∈ rankPath E S r x y := by
  classical
  let h := mask_word S
  rw [siteCode,evaluated_site h,trail,rankPath]
  dsimp only
  by_cases a : x ∈ S
  · rw [backward_names h ⟨x,a⟩]
    by_cases c : y ∈ S
    · rw [backward_names h ⟨y,c⟩,ite_eq_left ⟨Fin.isLt _,Fin.isLt _⟩,
        dite_eq_left ⟨a,c⟩,machine_tables e h b r u,trail_map]
      simp [pathTable,vector_read]
    rw [backward_absent h y c]
    simp [c]
  rw [backward_absent h x a]
  simp [a]

/-- Compute the block lists, retaining the global vertex names. -/
def traceBlocks (n : ℕ) (g d : BitStore) (r : ℕ) : List (List (Fin n)) :=
  let v := MaskOp.eval n d (.read 0)
  let a := forwardNames v
  let m := (pickNames v).length
  (coverLists (makeLists g a m).get r).map fun l => l.filterMap fun i => a[i.val]?

def plainBlocks (A : Layout E r S) := A.blocks.map (List.map Subtype.val)

theorem trace_blocks (e : ShowsGraph g E) (S : Finset (Fin n)) (r : ℕ) :
    traceBlocks n g (maskWord S) r = plainBlocks (rankLayout E S r) := by
  dsimp only [traceBlocks]
  rw [pick_length (mask_word S),mask_lists e (mask_word S)]
  simp only [plainBlocks,rankLayout,List.map_map,comp_def,trail_map]

theorem plain_blocks (A : Layout E r S) :
    plainBlocks A = (List.finRange A.blocks.length).map fun i =>
      (A.blocks.get i).map Subtype.val := by
  apply List.ext_getElem
  · simp [plainBlocks]
  intro i h j
  simp [plainBlocks]

end SparseFO
