module
public import SparseFO.GraphOrder
public import SparseFO.GreedyIntervals

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {X : Type} [Fintype X] {h : ℕ} (P : X → X → Bool) (balls l : List X)

structure FeeMeter (X : Type) where
  result : List X
  changes : X → ℕ
  visits : ℕ
  peak : ℕ

def stoppedMeter (s : List X) (w : X → ℕ) : FeeMeter X :=
  ⟨s,fun _ => 0,0,∑ z, w z⟩

def feeWrites (w : X → ℕ) (t : X → FeeTree X h) (b : List X) :=
  ∑ v ∈ l.toFinset, (CachedAdds P (MakeIndex P l) v w b (t v)).2

/-- Count the actual interval-tree visits, allowing even retired rows
to receive updates. A single vector records all doubling counts. -/
def measureSearch : ℕ → List X → (X → ℕ) → (X → FeeTree X h) → FeeMeter X
  | 0,s,w,_ => stoppedMeter s w
  | n+1,s,w,t =>
    if s.length ≤ 1 then stoppedMeter s w else match AccumulateFees t s with
    | none => stoppedMeter s w
    | some (_,x,y) =>
      let b := balls.filter fun z => SepBit P x z y
      let rows := fun v => Disable (CachedAdds P (MakeIndex P l) v w b (t v)).1 0 (l.idxOf x)
      let m := measureSearch n (s.filter (· != x)) (IncWeights P w x y) rows
      ⟨PutNext x y m.result,fun z => (if SepBit P x z y then 1 else 0) + m.changes z,
        feeWrites P l w t b + m.visits,max (∑ z, w z) m.peak⟩

theorem measure_search (n : ℕ) (s : List X) (w : X → ℕ) (t : X → FeeTree X h) :
    (measureSearch P balls l n s w t).result =
      CachedSearch P balls l (MakeIndex P l) n s w t := by
  induction n generalizing s w t with
  | zero => rfl
  | succ n ih =>
    rw [measureSearch,CachedSearch]
    split
    · rfl
    cases AccumulateFees t s with
    | none => rfl
    | some a => simp only [ih]

theorem separating_length (a : balls.Nodup) (b : balls.toFinset = univ) (x y : X) :
    (balls.filter fun z => SepBit P x z y).length =
      ∑ z, if SepBit P x z y then 1 else 0 := by
  rw [← List.toFinset_card_of_nodup (a.filter _),List.toFinset_filter,b,sum_indicator]

def VisitLimit (l : List X) (h B : ℕ) :=
  ∀ (v : X) (w : X → ℕ) (t : FeeTree X h) (b : List X),
    (CachedAdds P (MakeIndex P l) v w b t).2 ≤ b.length*B

omit [Fintype X] in
theorem fee_writes {B : ℕ} (lim : VisitLimit P l h B) (d : l.Nodup)
    (w : X → ℕ) (t : X → FeeTree X h) (b : List X) :
    feeWrites P l w t b ≤ l.length*(b.length*B) := by
  apply (sum_le_sum (s := l.toFinset) (fun v _ => lim v w (t v) b)).trans
  rw [sum_const,List.toFinset_card_of_nodup d,smul_eq_mul]

end
end SparseFO
