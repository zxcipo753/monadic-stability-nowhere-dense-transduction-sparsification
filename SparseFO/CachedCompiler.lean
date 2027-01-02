module
public import SparseFO.CachedDepth

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {n Q l : ℕ} {P : Type} {E : Fin n → Fin n → Prop} {S : Finset (Fin n)}

def cacheRows (s : Simple E) (x₀ : Fin n) : {l : ℕ} → {P : Type} → ScanRecipe Q l P →
    {S : Finset (Fin n)} → {H : PrefixRun E (3*Radius Q) l S} → SavedHistory H → Runner n P
  | _,_,.read j,S,_,_ =>
    let col := rankColumn x₀ S
    fun a => col (a j)
  | _,_,@ScanRecipe.combine _ _ _ _ _ _ src tab,S,_,b =>
    let col := rankColumn x₀ S
    let top := replyMemory fun i => cacheRows s x₀ (src i) b
    let lut := replyMemory tab
    fun a =>
      let v := replyMemory fun i => top i a
      col fun x => lut (fun i => v i x)
  | _,_,.any src,S,_,b =>
    let col := rankColumn x₀ S
    let top := cacheRows s x₀ src b
    fun a =>
      let v := top a
      let b := decide (∃ x ∈ S, v x = true)
      col fun _ => b
  | _,_,.around d src,S,_,b =>
    let col := rankColumn x₀ S
    let top := cacheRows s x₀ src b
    let rows := rankRows S (savedBall E S d)
    fun a => col (selectColumn S (top a) rows)
  | _,_,@ScanRecipe.split _ _ _ _ _ _ src sub,S,_,b =>
    if m : S.Nonempty then
      let L := rankLayout E S (Radius Q)
      let p := savedPaths b L
      let front := saveLayer E S (Radius Q)
      let names := fun j => sortedNames (p j)
      let route := blockOwner L m
      let col := rankColumn x₀ S
      let dispatch := branchMemory (fun j => pinAddresses (savedBlock E Q (names j))) route
        (cachedWhich route fun i => firstGone (names i))
        (fun j => cacheRows s x₀ (src j) b)
        (fun j z r => cacheRows s x₀ (sub z r) (pushHistory s b front (p j) (piece_sub L j)))
      fun a => col (dispatch a)
    else fun _ _ => false

theorem cache_rows (s : Simple E) (x₀ : Fin n) (r : ScanRecipe Q l P)
    {H : PrefixRun E (3*Radius Q) l S} (b : SavedHistory H) :
    cacheRows s x₀ r b = compileRows s x₀ r H := by
  induction r generalizing S with
  | read => rw [cacheRows,compileRows]
  | combine src tab ih => simp only [cacheRows,compileRows,ih]
  | any src ih => simp only [cacheRows,compileRows,ih]
  | around d src ih => simp only [cacheRows,compileRows,ih,saved_ball]
  | split src sub old child =>
    rw [cacheRows,compileRows]
    split
    · dsimp only
      rw [saved_paths b]
      simp only [saved_block,old,child]
    rfl

end
end SparseFO
