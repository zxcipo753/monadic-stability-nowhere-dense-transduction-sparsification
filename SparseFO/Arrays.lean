module
public import SparseFO.Sampling
public import Mathlib.Basic.Finite.Prod

@[expose] public section
open Filter
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {X I J : Type} {D : StructureOn L X} {M : Set X}
  {K : Structures L} {n : ℕ}

abbrev Cells (I J : Type) (n : ℕ) := (Fin n × I) ⊕ (Fin n × J)

def RowAt (i : Fin n) : Cells I J n → I ⊕ Cells I J n
  | .inl (k,v) => if k = i then .inl v else .inr (.inl (k,v))
  | .inr t => .inr (.inr t)

def ColAt (j : Fin n) : Cells I J n → J ⊕ Cells I J n
  | .inl t => .inr (.inl t)
  | .inr (k,v) => if k = j then .inl v else .inr (.inr (k,v))

def GetRow (a : Cells I J n → X) (i : Fin n) (v : I) := a (.inl (i,v))
def GetCol (a : Cells I J n → X) (j : Fin n) (v : J) := a (.inr (j,v))

theorem row_idem (i : Fin n) (a : Cells I J n → X) (x y : I → X) :
    Replace (RowAt i) (Replace (RowAt i) a x) y = Replace (RowAt i) a y := by
  funext v
  rcases v with ⟨k,v⟩|v
  · by_cases h : k = i <;> simp [Replace,RowAt,h]
  rfl

theorem col_idem (i : Fin n) (a : Cells I J n → X) (x y : J → X) :
    Replace (ColAt i) (Replace (ColAt i) a x) y = Replace (ColAt i) a y := by
  funext v
  rcases v with v|⟨k,v⟩
  · rfl
  by_cases h : k = i <;> simp [Replace,ColAt,h]

theorem row_comm {i j : Fin n} (ne : i ≠ j) (a : Cells I J n → X) (x y : I → X) :
    Replace (RowAt j) (Replace (RowAt i) a x) y =
    Replace (RowAt i) (Replace (RowAt j) a y) x := by
  funext v
  rcases v with ⟨k,v⟩|v
  · by_cases h : k = i
    · subst k
      simp [Replace,RowAt,ne]
    by_cases g : k = j
    · subst k
      simp [Replace,RowAt,ne.symm]
    simp [Replace,RowAt,h,g]
  rfl

theorem col_comm {i j : Fin n} (ne : i ≠ j) (a : Cells I J n → X) (x y : J → X) :
    Replace (ColAt j) (Replace (ColAt i) a x) y =
    Replace (ColAt i) (Replace (ColAt j) a y) x := by
  funext v
  rcases v with v|⟨k,v⟩
  · rfl
  by_cases h : k = i
  · subst k
    simp [Replace,ColAt,ne]
  by_cases g : k = j
  · subst k
    simp [Replace,ColAt,ne.symm]
  simp [Replace,ColAt,h,g]

theorem cross_comm (i j : Fin n) (a : Cells I J n → X) (x : I → X) (y : J → X) :
    Replace (ColAt j) (Replace (RowAt i) a x) y =
    Replace (RowAt i) (Replace (ColAt j) a y) x := by
  funext v
  rcases v with ⟨k,v⟩|⟨k,v⟩
  · by_cases h : k = i <;> simp [Replace,RowAt,ColAt,h]
  by_cases h : k = j <;> simp [Replace,RowAt,ColAt,h]

theorem grid_power [Finite I] [Finite J] (low : SingletonBounds K) (mem : K X D)
    (P : Ultrafilter (I → X)) (Q : Ultrafilter (J → X))
    (hp : Mean P (InBase M)) (hq : Mean Q (InBase M)) (s : Finset (Fin n)) :
    ∃ U : Ultrafilter (Cells I J n → X), Mean U (InBase M) ∧
      ∀ i ∈ s, Refresh D U P (RowAt i) ∧ Refresh D U Q (ColAt i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x,hx⟩ := Filter.Eventually.exists hp
    obtain ⟨y,hy⟩ := Filter.Eventually.exists hq
    let a : Cells I J n → X := Sum.elim (fun t => x t.2) (fun t => y t.2)
    refine ⟨pure a,?_,by simp⟩
    simp only [Mean,Ultrafilter.coe_pure,eventually_pure]
    rintro (u|v)
    · exact hx _
    exact hy _
  | @insert i s fresh ih =>
    obtain ⟨U,base,old⟩ := ih
    let V := InsertDraw U P (RowAt i)
    let W := InsertDraw V Q (ColAt i)
    refine ⟨W,insert_base _ _ _ (insert_base _ _ _ base hp) hq,?_⟩
    intro j hj
    have keep (r : Refresh D V P (RowAt j)) : Refresh D W P (RowAt j) :=
      refresh_old r Q _ (fun a y x => (cross_comm j i a x y).symm)
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨keep (refresh_new low mem U P _ (row_idem _)),
        refresh_new low mem V Q _ (col_idem _)⟩
    have ne : i ≠ j := fun e => fresh (e.symm ▸ hj)
    obtain ⟨r,c⟩ := old j hj
    exact ⟨keep (refresh_old r P _ (row_comm ne)),
      refresh_old (refresh_old c P _ (cross_comm i j)) Q _ (col_comm ne)⟩

def PutPair (a : Cells I J n → X) (i j : Fin n) (x : I → X) (y : J → X) :=
  Replace (ColAt j) (Replace (RowAt i) a x) y

theorem put_row (a : Cells I J n → X) (i j k : Fin n) (x : I → X) (y : J → X) :
    GetRow (PutPair a i j x y) k = if k = i then x else GetRow a k := by
  funext v
  by_cases h : k = i <;> simp [GetRow,PutPair,Replace,RowAt,ColAt,h]

theorem put_col (a : Cells I J n → X) (i j k : Fin n) (x : I → X) (y : J → X) :
    GetCol (PutPair a i j x y) k = if k = j then y else GetCol a k := by
  funext v
  by_cases h : k = j <;> simp [GetCol,PutPair,Replace,RowAt,ColAt,h]

theorem put_definable [Finite I] [Finite J] {a : Cells I J n → X} (ha : InBase M a)
    {R : (Cells I J n → X) → Prop} (h : Over D M R) (i j : Fin n) :
    BinaryOver D M (fun x y => R (PutPair a i j x y)) := by
  unfold BinaryOver PutPair
  let g := DoubleMap (RowAt (J := J) i) (ColAt (I := I) j)
  have e (v : I ⊕ J → X) : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by
    funext k
    cases k <;> rfl
  simp only [replace_twice,e]
  convert over_fix h (Sum.swap ∘ g) ha using 1
  funext t
  have eq : Sum.elim a t ∘ (Sum.swap ∘ g) = Replace g a t := by
    funext k
    simp only [Function.comp_apply,Replace]
    cases g k <;> rfl
  rw [eq]

end SparseFO
