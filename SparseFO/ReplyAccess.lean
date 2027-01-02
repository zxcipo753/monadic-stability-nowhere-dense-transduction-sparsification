module
public import SparseFO.LookupLimits

@[expose] public section
open Function Finset
namespace SparseFO
variable {I B : Type} [DecidableEq I]

def lookupVisits (key : I) : List (I × B) → ℕ
  | [] => 0
  | (i,_)::l => if i = key then 1 else 1+lookupVisits key l

theorem lookup_visits (key : I) (l : List (I × B)) :
    lookupVisits key l ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    cases a
    rw [lookupVisits,List.length_cons]
    split <;> omega

theorem lookup_without_default (key : I) (f fallback : I → B) (l : List I) (m : key ∈ l) :
    assocGet key fallback (l.map (fun i => (i,f i))) = f key := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    rw [List.map_cons,assocGet]
    split
    next h => rw [h]
    next h => exact ih ((List.mem_cons.mp m).resolve_left (Ne.symm h))

theorem dictionary_access [Fintype I] (l : List I)
    (all : (l : Multiset I) = (univ : Finset I).val) (f fallback : I → B) (key : I) :
    let rows := l.map (fun i => (i,f i))
    assocGet key fallback rows = replyMemory f key ∧
    lookupVisits key rows ≤ Fintype.card I := by
  have m : key ∈ l := by
    change key ∈ (l : Multiset I)
    rw [all]; exact mem_univ key
  have len := congrArg Multiset.card all
  refine ⟨by rw [reply_memory]; exact lookup_without_default _ _ _ _ m,?_⟩
  exact (lookup_visits _ _).trans (by rw [List.length_map]; exact len.le)

end SparseFO
