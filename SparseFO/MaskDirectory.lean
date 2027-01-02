module
public import SparseFO.MaskOps

@[expose] public section
open Function Finset
namespace SparseFO
variable {n m : ℕ} {S : Finset (Fin n)} {v : Vector Bool n}

def pickNames (v : Vector Bool n) := (List.finRange n).filter v.get

theorem picked_names (h : ShowsSet v S) : pickNames v = S.sort (· ≤ ·) := by
  refine List.Perm.eq_of_pairwise' ?_ (pairwise_sort S (· ≤ ·)) ?_
  · apply List.Pairwise.filter
    apply List.pairwise_iff_get.mpr
    intro i j t
    rw [List.get_finRange,List.get_finRange]
    exact t.le
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _) (sort_nodup _ _)).mpr
  intro x
  simp [h x]

theorem pick_length (h : ShowsSet v S) : (pickNames v).length = S.card := by
  rw [picked_names h,length_sort]

def forwardNames (v : Vector Bool n) := (pickNames v).toArray

def backwardNames (v : Vector Bool n) :=
  let l := pickNames v
  Vector.ofFn fun i : Fin n => l.idxOf i

theorem forward_names (h : ShowsSet v S) (i : Fin S.card) :
    (forwardNames v)[i.val]? = some (rankNumbers S i).val := by
  rw [forwardNames,List.getElem?_toArray,picked_names h,List.getElem?_eq_getElem
    (by rw [length_sort]; exact i.isLt)]
  change _ = some ((S.orderIsoOfFin rfl i).val)
  rw [coe_orderIsoOfFin_apply,orderEmbOfFin_apply]; rfl

theorem backward_names (h : ShowsSet v S) (x : ↥S) :
    (backwardNames v).get x.val = ((rankNumbers S).symm x).val := by
  rw [backwardNames]
  rw [vector_read,picked_names h]
  exact (S.orderIsoOfFin_symm_apply rfl x).symm

theorem backward_absent (h : ShowsSet v S) (x : Fin n) (e : x ∉ S) :
    (backwardNames v).get x = S.card := by
  simp only [backwardNames,vector_read,picked_names h]
  rw [List.idxOf_eq_length_iff.mpr (by simpa using e),length_sort]

end SparseFO
