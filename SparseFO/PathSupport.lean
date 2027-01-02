module
public import SparseFO.PathRows

@[expose] public section
open Function Finset
namespace SparseFO
variable {n : ℕ} {G : Fin n → Fin n → Prop} {A : AdjLists n} (h : ListsFor G A)
include h

theorem stored_path (x : Fin n) (r : ℕ) (y : Fin n) (l : List (Fin n))
    (e : (pathRow A x r).get y = some l) :
    l.length ≤ r+1 ∧ Within G (· ∈ l) x r y := by
  induction r generalizing y l with
  | zero =>
    rw [pathRow,vector_read] at e
    split at e
    next eq =>
      cases e
      exact ⟨le_rfl,List.mem_cons_self,eq⟩
    contradiction
  | succ r ih =>
    rw [pathRow,vector_read,pathStep] at e
    cases u : (pathRow A x r).get y with
    | some p =>
      rw [u] at e
      have eq : some p = some l := e
      have eq' := Option.some.inj eq
      subst l
      obtain ⟨a,b⟩ := ih y p u
      exact ⟨Nat.le_succ_of_le a,Or.inl b⟩
    | none =>
      rw [u] at e
      cases f : (A y).find? (fun z => ((pathRow A x r).get z).isSome) with
      | none => simp [f] at e
      | some z =>
        simp only [f] at e
        obtain ⟨p,a,rfl⟩ := Option.map_eq_some_iff.mp e
        obtain ⟨le,path⟩ := ih z p a
        exact ⟨Nat.succ_le_succ le,Or.inr ⟨List.mem_cons_self,z,
          within_mono path (fun _ m => List.mem_cons_of_mem _ m),
          (h.exactAt z y).mp (List.mem_of_find?_eq_some f)⟩⟩

theorem shortest_support (x y : Fin n) (r : ℕ) (l : List (Fin n))
    (e : ((pathTable A r).get x).get y = some l) :
    l.toFinset.card ≤ r+1 ∧ Within G (· ∈ l.toFinset) x r y ∧
    ∀ d, ClosedBall G d x y → l.length ≤ d+1 := by
  rw [pathTable,vector_read] at e
  obtain ⟨a,b⟩ := stored_path h x r y l e
  refine ⟨(List.toFinset_card_le _).trans a,within_mono b (fun _ m => List.mem_toFinset.mpr m),?_⟩
  intro d hit
  by_cases u : r ≤ d
  · exact a.trans (Nat.succ_le_succ u)
  have t := (path_row h d x y).mpr hit
  have keep (k) (le : d ≤ k) :
      (pathRow A x k).get y = (pathRow A x d).get y := by
    induction le with
    | refl => rfl
    | step _ ih =>
      rw [pathRow,vector_read,pathStep,ih]
      cases f : (pathRow A x d).get y with
      | none => rw [f] at t; contradiction
      | some => rfl
  rw [keep r (by omega)] at e
  exact (stored_path h x d y l e).1

end SparseFO
