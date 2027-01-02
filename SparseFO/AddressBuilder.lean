module
public import SparseFO.BranchMemory
public import SparseFO.ScanRecipe

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {n Q l : ℕ} {P : Type} {E : Fin n → Fin n → Prop} {S : Finset (Fin n)}

def cachedWhich {m k : ℕ} (route : Fin n → Fin m) (f : Fin m → Fin n → Option (Fin k)) :=
  let v := directVector route
  fun x => f (v x) x

theorem cached_which {m k : ℕ} (route : Fin n → Fin m) (f : Fin m → Fin n → Option (Fin k)) :
    cachedWhich route f = fun x => f (route x) x := by rw [cachedWhich,direct_vector]

def compileRows (s : Simple E) (x₀ : Fin n) : {l : ℕ} → {P : Type} → ScanRecipe Q l P →
    {S : Finset (Fin n)} → PrefixRun E (3*Radius Q) l S → Runner n P
  | _,_,.read j,S,_ =>
    let col := rankColumn x₀ S
    fun a => col (a j)
  | _,_,@ScanRecipe.combine _ _ _ _ _ _ src tab,S,H =>
    let col := rankColumn x₀ S
    let top := replyMemory fun i => compileRows s x₀ (src i) H
    let lut := replyMemory tab
    fun a =>
      let v := replyMemory fun i => top i a
      col fun x => lut (fun i => v i x)
  | _,_,.any src,S,H =>
    let col := rankColumn x₀ S
    let top := compileRows s x₀ src H
    fun a =>
      let v := top a
      let b := decide (∃ x ∈ S, v x = true)
      col fun _ => b
  | _,_,.around d src,S,H =>
    let col := rankColumn x₀ S
    let top := compileRows s x₀ src H
    let rows := rankRows S (rankBall E S d)
    fun a => col (selectColumn S (top a) rows)
  | _,_,@ScanRecipe.split _ _ _ _ _ _ src sub,S,H =>
    if m : S.Nonempty then
      let L := rankLayout E S (Radius Q)
      let p := rankPaths H L
      let names := fun j => sortedNames (p j)
      let route := blockOwner L m
      let col := rankColumn x₀ S
      let dispatch := branchMemory (fun j => pinAddresses (rankBlock E (names j))) route
        (cachedWhich route fun i => firstGone (names i))
        (fun j => compileRows s x₀ (src j) H)
        (fun j z r => compileRows s x₀ (sub z r) (AdvanceHistory s (p j) (piece_sub L j)))
      fun a => col (dispatch a)
    else fun _ _ => false

theorem array_ext {I B : Type} [Fintype I] (f : I → B) : storedArray f = f :=
  funext (stored_array f)

theorem rank_residual {C T : Finset (Fin n)} {k : ℕ} (d : CutNames C T k) :
    (rankBlock E d).child = T := rfl

theorem compile_rows (s : Simple E) (x₀ : Fin n) (r : ScanRecipe Q l P)
    (H : PrefixRun E (3*Radius Q) l S) (a : MarkInput n P) :
    compileRows s x₀ r H a = columnRun x₀ (buildScan s r H) S a := by
  induction r generalizing S with
  | read => rw [compileRows,buildScan,columnRun,rank_column]
  | combine src tab ih =>
    simp only [compileRows,buildScan,columnRun,rank_column,reply_memory,array_ext,ih]
  | any src ih =>
    simp only [compileRows,buildScan,columnRun,rank_column,ih]
  | around d src ih =>
    simp only [compileRows,buildScan,columnRun,rank_column,rank_rows,select_table,ih]
  | split src sub old child =>
    rw [compileRows,buildScan]
    split
    · simp only [cached_which,rank_column,branch_memory,columnRun,array_ext,old,child,rank_residual]
    · funext x
      simp [vacant,columnRun,store_column]

end
end SparseFO
