module
public import SparseFO.ReadRuns
public import SparseFO.BuildFees

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
section

variable {X : Type} {h : ℕ} (q : X → Bool)

theorem read_runs (l : List X) (i : ℕ) (g : i < 2^h) (t : FeeTree X h) (w : ℕ) :
    ReadFee (RunFees q w 0 l false t).1 0 i =
      if RunHit q 0 l i then RaiseKey w (ReadFee t 0 i) else ReadFee t 0 i := by
  simpa using read_run q w l 0 i false t g

theorem hit_place (l : List X) (o i : ℕ) (y : X) (g : l[i]? = some y) :
    RunHit q o l (o+i) = q y := by
  induction l generalizing o i with
  | nil => simp at g
  | cons u l ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at g
      simp [RunHit,g]
    | succ i =>
      rw [RunHit,ite_eq_right (by omega : o ≠ o+(i+1)),show o+(i+1) = o+1+i by omega]
      exact ih _ _ (by simpa using g)

def SepBit (P : X → X → Bool) (x z y : X) := !(P x z == P y z)

variable (P : X → X → Bool) (x : X) (w : X → ℕ) (l : List X)

def BallAdds : List X → FeeTree X h → FeeTree X h × ℕ
  | [],t => (t,0)
  | z::zs,t =>
    let a := RunFees (SepBit P x z) (w z) 0 l false t
    let b := BallAdds zs a.1
    (b.1,a.2+b.2)

theorem adds_valid (zs : List X) {t : FeeTree X h} (v : ValidFees t) :
    ValidFees (BallAdds P x w l zs t).1 := by
  induction zs generalizing t with
  | nil => exact v
  | cons z zs ih =>
    exact ih (run_valid _ _ _ _ _ v)

theorem adds_visits (zs : List X) (t : FeeTree X h) (b : ℕ)
    (few : ∀ z ∈ zs, Starts (fun y => SepBit P x z y) False l ≤ b) :
    (BallAdds P x w l zs t).2 ≤ zs.length * (b*(1+4*h)) := by
  induction zs generalizing t with
  | nil => simp [BallAdds]
  | cons z zs ih =>
    rw [BallAdds,List.length_cons,Nat.succ_mul,add_comm _ (b*(1+4*h))]
    refine Nat.add_le_add ((run_visits _ _ _ _ _ _).trans ?_) (ih _ ?_)
    · simpa using Nat.mul_le_mul_right (1+4*h) (few z List.mem_cons_self)
    exact fun u m => few u (List.mem_cons_of_mem _ m)

def ExtraFee (zs : List X) (y : X) :=
  (zs.map fun z => if SepBit P x z y then w z else 0).sum

theorem adds_read (zs : List X) (t : FeeTree X h) (i : ℕ) (g : i < 2^h) (y : X)
    (m : l[i]? = some y) :
    ReadFee (BallAdds P x w l zs t).1 0 i =
      RaiseKey (ExtraFee P x w zs y) (ReadFee t 0 i) := by
  induction zs generalizing t with
  | nil =>
    change ReadFee t 0 i = RaiseKey 0 (ReadFee t 0 i)
    rcases ReadFee t 0 i with _|⟨a,b⟩ <;> rfl
  | cons z zs ih =>
    have eq : RunHit (SepBit P x z) 0 l i = SepBit P x z y := by
      simpa using hit_place (SepBit P x z) l 0 i y m
    simp only [BallAdds,ih,read_runs _ _ _ g,eq,ExtraFee,List.map_cons,List.sum_cons]
    split
    · rw [raise_sum,add_comm]
    rw [zero_add]

end
end SparseFO
