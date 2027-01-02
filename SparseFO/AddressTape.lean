module
public import SparseFO.SerialDirectory

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} {m w : ℕ}

/-- Unary tracks with a terminating zero. The two option flags
separate the representation, occupancy and coordinate bits. -/
def unaryTrack (n : ℕ) := List.replicate n true ++ [false]

def slotTrack : FieldAddress → List Bool
  | none => [false]
  | some (i,none) => true :: (unaryTrack i ++ [false])
  | some (i,some (j,k)) => true :: (unaryTrack i ++ (true :: (unaryTrack j ++ unaryTrack k)))

def keyTrack (b : ℕ × FieldAddress) := unaryTrack b.1 ++ slotTrack b.2

theorem unary_prefix {n m : ℕ} {s t : List Bool}
    (h : unaryTrack n ++ s = unaryTrack m ++ t) : n = m ∧ s = t := by
  induction n generalizing m with
  | zero =>
    cases m <;> simp [unaryTrack,List.replicate_succ] at h ⊢
    exact h
  | succ n ih =>
    cases m with
    | zero => simp [unaryTrack,List.replicate_succ] at h
    | succ m =>
      have q : unaryTrack n ++ s = unaryTrack m ++ t := by
        simpa only [unaryTrack,List.replicate_succ,List.cons_append,List.cons.injEq,true_and] using h
      exact ⟨congrArg Nat.succ (ih q).1,(ih q).2⟩

theorem tracks_injective : Injective keyTrack := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  obtain ⟨rfl,t⟩ := unary_prefix h
  rcases a with _|⟨x,_|⟨u,v⟩⟩ <;> rcases b with _|⟨y,_|⟨z,q⟩⟩ <;>
    simp only [slotTrack,List.cons.injEq,Bool.false_eq_true,Bool.true_eq_false,
      false_and,true_and] at t
  · rfl
  all_goals
    obtain ⟨rfl,e⟩ := unary_prefix t
    simp only [List.cons.injEq,Bool.false_eq_true,Bool.true_eq_false,false_and,true_and] at e
  · rfl
  obtain ⟨rfl,a⟩ := unary_prefix e
  obtain ⟨rfl,_⟩ := unary_prefix (congrArg (fun l => l ++ []) a)
  rfl

def sameTrack : List Bool → List Bool → Bool × ℕ
  | [],[] => (true,2)
  | [],_::_ | _::_,[] => (false,2)
  | a::s,b::t => let v := sameTrack s t; (a == b && v.1,v.2+3)

theorem same_track (s t : List Bool) :
    ((sameTrack s t).1 = true ↔ s = t) ∧ (sameTrack s t).2 ≤ 3*s.length+2 := by
  induction s generalizing t with
  | nil => cases t <;> simp [sameTrack]
  | cons a s ih =>
    cases t with
    | nil => simp [sameTrack]
    | cons b t =>
      obtain ⟨e,d⟩ := ih t
      simp only [sameTrack,List.length_cons,Bool.and_eq_true,beq_iff_eq,e,List.cons.injEq]
      exact ⟨trivial,by omega⟩

/-- The returned index counts earlier records. Charge for rewinding
the query, finishing the current record and incrementing the counter. -/
def locateTrack (s : List Bool) : List (List Bool) → ℕ × ℕ
  | [] => (0,1)
  | t::l =>
    let a := sameTrack t s
    let c := a.2 + t.length + 3
    if a.1 then (0,c) else
      let b := locateTrack s l
      (b.1+1,b.2+c)

theorem locate_track (k : ℕ × FieldAddress) (l : List (ℕ × FieldAddress)) :
    let t := locateTrack (keyTrack k) (l.map keyTrack)
    t.1 = l.idxOf k ∧ t.2 ≤ 1 + ((l.map fun z => 4*(keyTrack z).length+5).sum) := by
  induction l with
  | nil => simp [locateTrack]
  | cons z l ih =>
    obtain ⟨u,v⟩ := same_track (keyTrack z) (keyTrack k)
    rw [tracks_injective.eq_iff] at u
    dsimp only [List.map,locateTrack,List.sum_cons] at ih ⊢
    by_cases h : z = k
    · subst z; rw [ite_eq_left_of_eq_true _ _ (eq_true (u.mpr rfl)),List.idxOf_cons_self]; exact ⟨rfl,by omega⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false (mt u.mp h))]
    simp only [List.idxOf_cons,beq_iff_eq,h,ite_false,ih.1]
    exact ⟨trivial,by omega⟩

end SparseFO
