module
public import SparseFO.GreedyScan

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
section

variable {X : Type} [DecidableEq X] {h : ℕ}

def PutNext (x y : X) : List X → List X
  | [] => []
  | z::l => if y = z then x::z::l else z::PutNext x y l

theorem put_next (x y : X) (l : List X) : PutNext x y l = PlaceBefore x y l := by
  induction l with
  | nil => rfl
  | cons z l ih => by_cases e : y = z <;> simp [PutNext,PlaceBefore,ih,e]

def SeedRow (l : List X) (h : ℕ) (x : X) :=
  BuildFees (fun i => (l[i]?).bind fun y => if x = y then none else some (0,y)) h 0

def IncWeights (P : X → X → Bool) (w : X → ℕ) (x y z : X) :=
  w z + if SepBit P x z y then w z else 0

def TreeSearch (P : X → X → Bool) (balls l : List X) :
    ℕ → List X → (X → ℕ) → (X → FeeTree X h) → List X
  | 0,s,_,_ => s
  | n+1,s,w,t =>
    if s.length ≤ 1 then s else match AccumulateFees t s with
    | none => s
    | some (_,x,y) =>
      let a := balls.filter fun z => SepBit P x z y
      let rows := fun v => Disable (BallAdds P v w l a (t v)).1 0 (l.idxOf x)
      PutNext x y (TreeSearch P balls l n (s.filter (· != x)) (IncWeights P w x y) rows)

def ComputeOrder (P : X → X → Bool) (balls l : List X) (h : ℕ) :=
  TreeSearch P balls l l.length l (fun _ => 1)
    (fun v => (BallAdds P v (fun _ => 1) l balls (SeedRow l h v)).1)

theorem seed_row (l : List X) (h : ℕ) (x : X) : SeedRow l h x = BlankFees l.toFinset x l h := by
  unfold SeedRow BlankFees
  congr 1
  funext i
  cases g : l[i]? with
  | none => rfl
  | some y =>
    have m : y ∈ l.toFinset := List.mem_toFinset.mpr (List.mem_iff_getElem?.mpr ⟨i,g⟩)
    by_cases e : x = y <;> simp [FeeSlot,m,e]

omit [DecidableEq X] in
theorem inc_weights (P : X → X → Bool) (w : X → ℕ) (x y : X) :
    IncWeights P w x y = DoubleWeight (BitRelation P) w (x,y) := by
  funext z
  simp only [IncWeights,DoubleWeight,sep_bit]

end
end SparseFO
