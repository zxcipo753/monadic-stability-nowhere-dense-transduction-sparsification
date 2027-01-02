module
public import SparseFO.MaskGraph

@[expose] public section
open Function Finset
namespace SparseFO
variable {n m : ℕ} {S : Finset (Fin n)} {v : Vector Bool n}

abbrev Paths (m : ℕ) := Vector (PathRow m) m

inductive PathBatch where
  | empty
  | add (r : PathOp) (tail : PathBatch)

def PathBatch.eval (A : InLists m) : PathBatch → List (Paths m)
  | .empty => []
  | .add r p => (Vector.ofFn (fun i => r.eval A i)) :: p.eval A

def PathBatch.steps (A : InLists m) : PathBatch → ℕ
  | .empty => 1
  | .add r p => 1 + (∑ _ : Fin m, (1+r.steps A)) + p.steps A

def throughRadii (b : ℕ) := ((List.range (b+1)).map waves).foldr PathBatch.add .empty

theorem tables_value (A : InLists m) (b : ℕ) :
    (throughRadii b).eval A = (List.range (b+1)).map (pathTable A.get) := by
  unfold throughRadii
  generalize List.range _ = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,List.foldr_cons,PathBatch.eval,waves_value,pathTable,ih]

theorem tables_steps (A : InLists m) (b : ℕ) :
    (throughRadii b).steps A =
      1+(b+1)*(m+1) + ∑ r ∈ range (b+1), tableAccess A.get r := by
  have e (l : List ℕ) :
      ((l.map waves).foldr PathBatch.add .empty).steps A =
        1+l.length*(m+1) + (l.map (tableAccess A.get)).sum := by
    induction l with
    | nil => simp [PathBatch.steps]
    | cons i l ih =>
      rw [List.map_cons,List.foldr_cons,PathBatch.steps,waves_steps,ih,List.length_cons,
        List.map_cons,List.sum_cons]
      simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,tableAccess]
      ring
  rw [throughRadii,e,List.length_range,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]

def routeTable (T : Array (Paths m)) (r i j : ℕ) : Option (List (Fin m)) := do
  let a ← T[r]?
  let row ← a.toArray[i]?
  let path ← row.toArray[j]?
  path

def machineTables (g : BitStore) (v : Vector Bool n) (m b : ℕ) :=
  let a := makeLists g (forwardNames v) m
  ((throughRadii b).eval a).toArray

variable {g : BitStore} {E : Fin n → Fin n → Prop}

theorem machine_tables (e : ShowsGraph g E) (h : ShowsSet v S) (b r : ℕ) (l : r ≤ b)
    (x y : Fin S.card) :
    routeTable (machineTables g v S.card b) r x.val y.val =
      (pathRow (rankLists E S) x r).get y := by
  simp only [routeTable,machineTables,tables_value,mask_lists e h,List.getElem?_toArray,
    List.getElem?_map,List.getElem?_eq_getElem (by rw [List.length_range]; omega : r < (List.range (b+1)).length),
    List.getElem_range,Option.map_some]
  simp [pathTable,x.isLt,y.isLt,Vector.get]

end SparseFO
