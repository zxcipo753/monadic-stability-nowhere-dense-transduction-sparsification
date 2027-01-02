module
public import SparseFO.PressRun

@[expose] public section
open Function Finset
namespace SparseFO


variable {n l r : ℕ}

/-- Even when no graph hypotheses are available a distance pass adds at
most one entry to the predecessor list carried by the preceding pass. -/
theorem path_words (A : AdjLists n) (x y : Fin n) (r : ℕ) :
    (((pathRow A x r).get y).getD []).length ≤ r+1 := by
  induction r generalizing y with
  | zero => rw [pathRow,vector_read]; split <;> simp
  | succ r ih =>
    rw [pathRow,vector_read,pathStep]
    cases e : (pathRow A x r).get y with
    | some p =>
      have h := ih y
      rw [e] at h
      exact h.trans (Nat.le_succ _)
    | none =>
      dsimp only
      split
      · exact Nat.zero_le _
      next z _ =>
        have h := ih z
        cases b : (pathRow A x r).get z <;> simp [b] at h ⊢
        exact h

def pathSlice (a : SiteData n) (r : ℕ) (x y : Fin n) :=
  let i := a.index.get x
  let j := a.index.get y
  if i < a.size ∧ j < a.size then (routeTable a.paths r i j).getD [] else []

theorem path_slice (g d : BitStore) (r : ℕ) (x y : Fin n) :
    (pathSlice ((siteCode r).eval n g d) r x y).length ≤ r+1 := by
  let v := MaskOp.eval n d (.read 0)
  let a := pickNames v
  let A := makeLists g a.toArray a.length
  have bound (i j : ℕ) (u : i < a.length) (w : j < a.length) :
      ((routeTable ((throughRadii r).eval A).toArray r i j).getD []).length ≤ r+1 := by
    rw [tables_value]
    simp only [routeTable,List.getElem?_toArray,List.getElem?_map,
      List.getElem?_eq_getElem (by simp : r < (List.range (r+1)).length),
      List.getElem_range,Option.map_some,pathTable]
    change ((do
      let row ← (Vector.ofFn fun x => pathRow A.get x r).toArray[i]?
      let p ← row.toArray[j]?
      p).getD []).length ≤ _
    simp only [Vector.getElem?_toArray,Vector.getElem?_eq_getElem u,Vector.getElem?_eq_getElem w,
      Vector.getElem_ofFn]
    exact path_words A.get ⟨i,u⟩ ⟨j,w⟩ r
  let z := (siteCode r).eval n g d
  by_cases h : z.index.get x < z.size ∧ z.index.get y < z.size
  · rw [pathSlice,ite_eq_left h]
    exact bound _ _ h.1 h.2
  rw [pathSlice,ite_eq_right h]
  exact Nat.zero_le _

def ShortStack (F : TrailStack n l) (r : ℕ) :=
  ∀ i x, (pathSlice (F i).table (3*r) x (F i).origin).length ≤ 3*r+1

theorem push_short (F : TrailStack n l) (t : ShortStack F r) (g d : BitStore)
    (x : Fin n) :
    ShortStack (Fin.lastCases (motive := fun _ => Footprint n)
      ⟨x,(siteCode (3*r)).eval n g d⟩ F) r := by
  intro i y
  cases i using Fin.lastCases with
  | last => rw [Fin.lastCases_last]; exact path_slice g d (3*r) y x
  | cast j => rw [Fin.lastCases_castSucc]; exact t j y

def pollList {X : Type} (f : X → Press n Bool) : List X → Press n Bool
  | [] => deposit false
  | i::l => (f i).join (pollList f l) (· || ·)

theorem poll_list {X : Type} (f : X → Press n Bool) (l : List X) :
    (pollList f l).out = l.any (fun i => (f i).out) ∧
    (pollList f l).cost = (l.map (fun i => (f i).cost+1)).sum + 1 := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l h =>
    rw [pollList,join_result,join_cost,h.1,h.2,List.any_cons,List.map_cons,List.sum_cons]
    exact ⟨rfl,by omega⟩

def probePath (a : Footprint n) (r : ℕ) (y x : Fin n) :=
  (deposit (n := n) (pathSlice a.table (3*r) y a.origin)).thenDo fun l =>
    pollList (fun i => deposit (a.table.names[i.val]? == some x)) l

theorem probe_path (a : Footprint n) (r : ℕ) (y x : Fin n) :
    (probePath a r y x).out = (trail a.table (3*r) y a.origin).contains x ∧
    (probePath a r y x).cost = 2*(pathSlice a.table (3*r) y a.origin).length+2 := by
  simp only [probePath,press_result,press_cost,put_read,put_cost,(poll_list _ _).1,(poll_list _ _).2]
  constructor
  · rw [pathSlice,trail]
    split
    · apply Bool.eq_iff_iff.mpr; simp
    rfl
  simp [mul_comm]; omega

end SparseFO
