module
public import SparseFO.TreeOrdering

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
section

variable {X : Type} {h : ℕ} (q : X → Bool)

abbrev Endpoints := List (ℕ × ℕ)

def RunPlan : ℕ → List X → Bool → Endpoints
  | _,[],_ => []
  | o,u::l,p =>
    if q u && !p then (o,RunEnd q (o+1) l)::RunPlan (o+1) l true
    else RunPlan (o+1) l (q u)

def ReplayPlan (x : ℕ) : Endpoints → FeeTree X h → FeeTree X h × ℕ
  | [],t => (t,0)
  | (a,b)::l,t =>
    let u := AddFee a b x t 0
    let v := ReplayPlan x l u.1
    (v.1,u.2+v.2)

theorem plan_length (l : List X) (o : ℕ) (p : Bool) :
    (RunPlan q o l p).length = Starts (fun u => q u) p l := by
  induction l generalizing o p with
  | nil => rfl
  | cons u l ih =>
    rw [RunPlan,Starts]
    cases a : q u <;> cases p <;> simp [ih,add_comm]

theorem replay_plan (l : List X) (o : ℕ) (p : Bool) (x : ℕ) (t : FeeTree X h) :
    ReplayPlan x (RunPlan q o l p) t = RunFees q x o l p t := by
  induction l generalizing o p t with
  | nil => rfl
  | cons u l ih =>
    rw [RunPlan,RunFees]
    split
    · simp only [ReplayPlan,ih]
    exact ih _ _ _

abbrev IntervalIndex (X : Type) := X → Bool → Endpoints

def MakeIndex (P : X → X → Bool) (l : List X) : IntervalIndex X :=
  fun z b => RunPlan (fun u => !(b == P u z)) 0 l false

def CachedAdds (P : X → X → Bool) (a : IntervalIndex X) (v : X) (w : X → ℕ) :
    List X → FeeTree X h → FeeTree X h × ℕ
  | [],t => (t,0)
  | z::zs,t =>
    let u := ReplayPlan (w z) (a z (P v z)) t
    let b := CachedAdds P a v w zs u.1
    (b.1,u.2+b.2)

theorem cached_adds (P : X → X → Bool) (l : List X) (v : X) (w : X → ℕ) (zs : List X)
    (t : FeeTree X h) : CachedAdds P (MakeIndex P l) v w zs t = BallAdds P v w l zs t := by
  induction zs generalizing t with
  | nil => rfl
  | cons z zs ih =>
    rw [CachedAdds,BallAdds]
    simp only [MakeIndex,replay_plan]
    rw [ih]
    rfl

end
end SparseFO
