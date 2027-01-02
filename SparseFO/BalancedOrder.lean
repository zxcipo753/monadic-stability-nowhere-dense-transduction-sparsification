module
public import SparseFO.CachedRuns

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
section

variable {X : Type} [DecidableEq X] {h : ℕ} (P : X → X → Bool) (balls : List X)

def CachedSearch (l : List X) (a : IntervalIndex X) :
    ℕ → List X → (X → ℕ) → (X → FeeTree X h) → List X
  | 0,s,_,_ => s
  | n+1,s,w,t =>
    if s.length ≤ 1 then s else match AccumulateFees t s with
    | none => s
    | some (_,x,y) =>
      let b := balls.filter fun z => SepBit P x z y
      let rows := fun v => Disable (CachedAdds P a v w b (t v)).1 0 (l.idxOf x)
      PutNext x y (CachedSearch l a n (s.filter (· != x)) (IncWeights P w x y) rows)

theorem cached_search (l : List X) (n : ℕ) (s : List X) (w : X → ℕ) (t : X → FeeTree X h) :
    CachedSearch P balls l (MakeIndex P l) n s w t = TreeSearch P balls l n s w t := by
  induction n generalizing s w t with
  | zero => rfl
  | succ n ih =>
    rw [CachedSearch,TreeSearch]
    split
    · rfl
    cases AccumulateFees t s with
    | none => rfl
    | some a => simp only [ih,cached_adds]

def SortFresh (l : List X) :=
  let a := MakeIndex P l
  let h := Nat.log 2 (l.length+1) + 1
  CachedSearch P balls l a l.length l (fun _ => 1)
    (fun v => (CachedAdds P a v (fun _ => 1) balls (SeedRow l h v)).1)

theorem fresh_order (l : List X) :
    SortFresh P balls l = ComputeOrder P balls l (BinaryLength l.length) := by
  simp only [SortFresh,ComputeOrder,cached_search,cached_adds,BinaryLength]

def SortHalves : ℕ → List X → List X
  | 0,l => SortFresh P balls l
  | n+1,l =>
    if l.length ≤ 1 then l
    else
      let m := l.length / 2
      SortFresh P balls (SortHalves n (l.take m) ++ SortHalves n (l.drop m))

def BallOrder (l : List X) := SortHalves P balls (Nat.log 2 (l.length+1) + 1) l

end
end SparseFO
