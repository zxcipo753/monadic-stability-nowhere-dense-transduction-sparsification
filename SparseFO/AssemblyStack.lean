module
public import SparseFO.FiniteExecution
public import SparseFO.PhysicalSites

@[expose] public section
open Function Finset
namespace SparseFO
variable {n m : ℕ} {P : Type}

/-- The output is a cons list. Traversal proceeds backwards, so that
joining a job never copies an already generated instruction list. -/
inductive WriteTask (n : ℕ) : Type 1 where
  | visit {P : Type} (key : P → ℕ) (p : Assembly n P)
  | issue (m : ℕ)
  | batch {P : Type} (key : P → ℕ) (m : ℕ) (jobs : Fin m → Assembly n P)
      (left : List (Fin m))

abbrev WriteState (n : ℕ) := List (WriteTask n) × ObjectTape n

def assembleStep : WriteState n → ObjectTape n ⊕ WriteState n
  | ([],out) => .inl out
  | (.visit f (.put b l)::t,out) =>
    .inr (t,.put (numberCell f b) (l.map (numberCell f)) :: out)
  | (.visit f (.fetch k b l)::t,out) =>
    .inr (t,.fetch (k.map (numberPair f)) b l :: out)
  | (.visit f (.mux z p q)::t,out) =>
    .inr (.visit f q :: .visit f p :: t,.choose (numberPort f z) :: out)
  | (.visit f (.bank m jobs useRows)::t,out) =>
    .inr (.visit Fin.val useRows :: .issue m :: .batch f m jobs (List.finRange m) :: t,.leave :: out)
  | (.issue m::t,out) => .inr (t,.enter m :: out)
  | (.batch _ _ _ []::t,out) => .inr (t,out)
  | (.batch f m jobs (i::l)::t,out) => .inr (.visit f (jobs i) :: .batch f m jobs l :: t,out)

def assemblyMoves : {P : Type} → Assembly n P → ℕ
  | _,.put _ _ => 1
  | _,.fetch _ _ _ => 1
  | _,.mux _ p q => assemblyMoves q + assemblyMoves p + 1
  | _,.bank _ jobs body => assemblyMoves body + (∑ i, (1+assemblyMoves (jobs i))) + 3

def WriterCorrect (f : P → ℕ) (p : Assembly n P) :=
  ∀ (t : List (WriteTask n)) (l : ObjectTape n) (k : ℕ) (y : ObjectTape n),
    ReachesOutput assembleStep (t,tapeOf f p ++ l) k y →
    ReachesOutput assembleStep (.visit f p :: t,l) (assemblyMoves p+k) y

theorem batch_execution (f : P → ℕ) (jobs : Fin m → Assembly n P)
    (a : ∀ i, WriterCorrect f (jobs i)) (b : List (Fin m))
    (t : List (WriteTask n)) (l : ObjectTape n) (k : ℕ) (y : ObjectTape n)
    (h : ReachesOutput assembleStep (t,(b.reverse.flatMap fun i => tapeOf f (jobs i)) ++ l) k y) :
    ReachesOutput assembleStep (.batch f m jobs b :: t,l)
      ((b.map fun i => 1+assemblyMoves (jobs i)).sum+1+k) y := by
  induction b generalizing l with
  | nil =>
    simp only [List.map_nil,List.sum_nil,zero_add,Nat.one_add]
    exact .next rfl h
  | cons i b ih =>
    rw [List.reverse_cons,List.flatMap_append,List.flatMap_singleton,List.append_assoc] at h
    rw [List.map_cons,List.sum_cons,show ∀ v z : ℕ, 1+v+z+1+k = (v+(z+1+k))+1 by intros; omega]
    exact .next rfl (a i _ _ _ _ (ih _ h))

theorem assembly_moves (p : Assembly n P) :
    assemblyMoves p ≤ 3 * panelVisits (fun _ => 0) (fun _ => 0) p := by
  induction p with
  | put | fetch => rw [assemblyMoves,panelVisits]; omega
  | mux _ _ _ a b => rw [assemblyMoves,panelVisits]; omega
  | bank m jobs body ih h =>
    rw [assemblyMoves,panelVisits,mul_add,mul_add,mul_sum]
    have u : (∑ i, (1+assemblyMoves (jobs i))) ≤
        ∑ i, 3*(1+panelVisits (fun _ => 0) (fun _ => 0) (jobs i)) :=
      sum_le_sum fun i _ => by have := ih i; omega
    omega

end SparseFO
