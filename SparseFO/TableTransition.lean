module
public import SparseFO.TrialTransition

@[expose] public section
open Function Finset
namespace SparseFO


variable (e : EnumPlan)

abbrev MillPath := EventPath (trialStep e)

theorem begin_move {x y z : TrialStack} {t : ℕ} (h : trialStep e x = (.move,y))
    (r : MillPath e y t z) : MillPath e x (1+t) z := .tick h r

theorem replace_move {x y z : TrialStack} {t : ℕ} (h : trialStep e x = trialStep e y)
    (r : MillPath e y (1+t) z) : MillPath e x (1+t) z := by
  generalize u : 1+t = w at r ⊢
  cases r with
  | stay => omega
  | tick p q => exact .tick (h.trans p) q

variable {I : Type} [Fintype I]

theorem columns_path {B : I → Type} (v : ∀ i, Feed (B i))
    (ih : ∀ i (k : B i → TrialStack), MillPath e (.field (v i) k) (v i).ticks (k (v i).result))
    (l : List I) (k : Filled B l → TrialStack) :
    MillPath e (.columns v l k) (1+(l.map fun i => 1+(v i).ticks).sum)
      (k (fun j _ => (v j).result)) := by
  induction l with
  | nil =>
    have u : (noEntries : Filled B []) = (fun j _ => (v j).result) := by
      funext _ h; simp at h
    exact begin_move e (by rw [trialStep,openColumns,u]) (.stay _)
  | cons i l ind =>
    let _ := e.equal I
    rw [List.map_cons,List.sum_cons,add_assoc 1 (v i).ticks,add_left_comm 1 (v i).ticks]
    rw [← add_entry (fun i => (v i).result) i l]
    refine begin_move e (y := .field (v i) fun x => .columns v l fun t => k (addEntry x t)) rfl ?_
    exact (ih i _).join (ind (fun t => k (addEntry (v i).result t)))

theorem records_path {B : I → Type 1} (v : ∀ i, RecordFeed (B i))
    (ih : ∀ i (k : B i → TrialStack), MillPath e (.parse (v i) k) (v i).ticks (k (v i).value))
    (l : List I) (k : Filled B l → TrialStack) :
    MillPath e (.records v l k) (1+(l.map fun i => 1+(v i).ticks).sum)
      (k (fun j _ => (v j).value)) := by
  induction l with
  | nil =>
    have u : (noEntries : Filled B []) = (fun j _ => (v j).value) := by
      funext _ h; simp at h
    exact begin_move e (by rw [trialStep,openRecords,u]) (.stay _)
  | cons i l ind =>
    let _ := e.equal I
    rw [List.map_cons,List.sum_cons,add_assoc 1 (v i).ticks,add_left_comm 1 (v i).ticks]
    rw [← add_entry (fun i => (v i).value) i l]
    refine begin_move e (y := .parse (v i) fun x => .records v l fun t => k (addEntry x t)) rfl ?_
    exact (ih i _).join (ind (fun t => k (addEntry (v i).value t)))

end SparseFO
