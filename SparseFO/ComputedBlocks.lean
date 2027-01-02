module
public import SparseFO.BallWork

@[expose] public section
open Function Finset
namespace SparseFO
variable {n : ℕ} {G : Fin n → Fin n → Prop} {A : AdjLists n}

def splitInside {X : Type} (p : X → Bool) : List X → List X × List X
  | [] => ([],[])
  | x::xs => if p x then
      let u := splitInside p xs
      (x::u.1,u.2)
    else ([],x::xs)

theorem split_inside {X : Type} (p : X → Bool) (l : List X) :
    let z := splitInside p l
    l = z.1 ++ z.2 ∧ (∀ x ∈ z.1, p x = true) ∧ ¬ Begins (fun x => p x = true) z.2 := by
  induction l with
  | nil => simp [splitInside,Begins]
  | cons x l ih =>
    by_cases a : p x = true
    · obtain ⟨e,t,b⟩ := ih
      simp only [splitInside,a,↓reduceIte,List.cons_append,List.cons.injEq]
      exact ⟨⟨trivial,e⟩,fun y m => (List.mem_cons.mp m).elim (fun f => f.symm ▸ a) (t y),b⟩
    simp [splitInside,a,Begins]

def cutBlocks (p : Fin n → Fin n → Bool) : ℕ → List (Fin n) → List (List (Fin n))
  | 0,_ => []
  | _+1,[] => []
  | k+1,v::l =>
    let z := splitInside (p v) l
    (v::z.1)::cutBlocks p k z.2

theorem cut_blocks {p : Fin n → Fin n → Bool} {r : ℕ} (eq : BitRelation p = ClosedBall G (2*r))
    (k : ℕ) (l : List (Fin n)) (size : l.length ≤ k) :
    BallBlocks G r l (cutBlocks p k l) := by
  induction k generalizing l with
  | zero =>
    have t := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero size)
    subst l
    exact .done
  | succ k ih =>
    cases l with
    | nil => exact .done
    | cons v l =>
      obtain ⟨e,u,b⟩ := split_inside (p v) l
      have len := congrArg List.length e
      rw [List.length_append] at len
      rw [List.length_cons] at size
      have tail := ih (splitInside (p v) l).2 (by omega)
      have a : (fun x => p v x = true) = ClosedBall G (2*r) v := congrFun eq v
      have near : ∀ x ∈ (splitInside (p v) l).1, ClosedBall G (2*r) v x := by rw [← a]; exact u
      rw [a] at b
      have f := BallBlocks.step v _ _ _ near b tail
      rw [List.cons_append,← e] at f
      exact f

def graphLine (A : AdjLists n) (r : ℕ) := BallOrder (ballBits A r) (List.finRange n) (List.finRange n)

def coverLists (A : AdjLists n) (r : ℕ) :=
  cutBlocks (ballBits A (2*r)) n (graphLine A r)

theorem computed_line (h : ListsFor G A) (r : ℕ) :
    GreedyList (ClosedBall G r) univ (fun _ => 1) (graphLine A r) ∧
    BallBlocks G r (graphLine A r) (coverLists A r) := by
  let eq : DecidableEq (Fin n) := fun i j => Classical.propDecidable (i = j)
  have full : @List.toFinset (Fin n) eq (List.finRange n) = univ := by
    rw [Subsingleton.elim eq (instDecidableEqFin n)]
    ext i
    simp
  have g := halves_greedy (ballBits A r) (List.nodup_finRange n) full
    (List.nodup_finRange n) (Nat.log 2 ((List.finRange n).length+1)+1)
  have len := (greedy_perm (ballBits A r) (List.nodup_finRange n) rfl g).length_eq
  have same : graphLine A r = @BallOrder (Fin n) eq (ballBits A r)
      (List.finRange n) (List.finRange n) :=
    congrArg (fun dec => @BallOrder (Fin n) dec (ballBits A r)
      (List.finRange n) (List.finRange n)) (Subsingleton.elim _ _)
  rw [full,ball_bits h] at g
  have q : GreedyList (ClosedBall G r) univ (fun _ => 1) (graphLine A r) := by
    rw [same]
    exact g
  refine ⟨q,cut_blocks (ball_bits h _) _ _ ?_⟩
  rw [same]
  exact len.le.trans (List.length_finRange.le)

end SparseFO
