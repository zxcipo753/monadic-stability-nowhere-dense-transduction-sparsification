module
public import SparseFO.CompiledEvaluator

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {n l r : ℕ} {E : Fin n → Fin n → Prop} {S C : Finset (Fin n)}

abbrev PathReader (n : ℕ) := Fin n → Fin n → Finset (Fin n)

/-- Freeze a table and its two index maps before either endpoint
is known. The returned reader only projects the stored row. -/
def pathReader (E : Fin n → Fin n → Prop) (S : Finset (Fin n)) (r : ℕ) : PathReader n :=
  let table := pathTable (rankLists E S) r
  let idx := vertexMap S
  let names := liveNames S
  fun x y => match idx x,idx y with
  | some i,some j => (((table.get i).get j).getD []).toFinset.image names
  | _,_ => ∅

theorem path_reader (E : Fin n → Fin n → Prop) (S : Finset (Fin n)) (r : ℕ) :
    pathReader E S r = rankPath E S r := by
  funext x y
  by_cases a : x ∈ S <;> by_cases b : y ∈ S <;>
    simp [pathReader,vertexMap,liveNames,direct_vector,rankPath,a,b]

structure SavedHistory (H : PrefixRun E (3*r) l S) where
  rows : Fin l → PathReader n
  law : ∀ i, rows i = rankPath E (earlierSet H i) (3*r)

def emptyHistory (E : Fin n → Fin n → Prop) (r : ℕ) (S : Finset (Fin n)) :
    SavedHistory (FreshRun E (3*r) S) := ⟨Fin.elim0,fun i => i.elim0⟩

variable {H : PrefixRun E (3*r) l S}

def saveLayer (E : Fin n → Fin n → Prop) (S : Finset (Fin n)) (r : ℕ) :
    {t : PathReader n // t = rankPath E S (3*r)} :=
  ⟨pathReader E S (3*r),path_reader E S (3*r)⟩

def pushHistory (s : Simple E) (b : SavedHistory H)
    (front : {t : PathReader n // t = rankPath E S (3*r)}) (p : PathChoice H C) (m : C ⊆ S) :
    SavedHistory (AdvanceHistory s p m) := by
  refine ⟨Fin.lastCases front.val b.rows,?_⟩
  intro i
  cases i using Fin.lastCases with
  | last =>
    have e : earlierSet (AdvanceHistory s p m) (Fin.last l) = S := by
      ext x
      simp [earlierSet,AdvanceHistory]
    rw [e,Fin.lastCases_last,front.property]
  | cast i =>
    have e : earlierSet (AdvanceHistory s p m) (Fin.castSucc i) = earlierSet H i := by
      ext x
      simp [earlierSet,AdvanceHistory]
    rw [e,Fin.lastCases_castSucc,b.law]

def savedPaths (b : SavedHistory H) (A : Layout E r S) (i : BlockId A) :
    PathChoice H (ClusterPiece A i) := by
  let f := fun j => b.rows j (headVertex A i).val (H.past.c j)
  have same : f = backPath H A i := by
    funext j
    simp only [f,b.law,backPath]
  refine ⟨_,(head_vertex A i).1,(head_vertex A i).2,f,?_,?_,?_⟩
  · rw [same]; exact fun k => (back_path H A i k).1
  · rw [same]; exact fun k => (back_path H A i k).2.1
  rw [same]; exact fun k => (back_path H A i k).2.2

theorem saved_paths (b : SavedHistory H) (A : Layout E r S) :
    savedPaths b A = rankPaths H A := by
  funext i
  have e : b.rows = fun j => rankPath E (earlierSet H j) (3*r) := funext b.law
  simp only [savedPaths,e,rankPaths]
  rfl

end
end SparseFO
