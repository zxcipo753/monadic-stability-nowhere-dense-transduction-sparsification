module
public import SparseFO.UniformTrials

@[expose] public section
open Function Finset
namespace SparseFO


/-- Instructions move records or access a numerical primitive. The
tariff for a numerical operation depends on its operands. -/
inductive TrialEvent where
  | move
  | unzip (n : ℕ)
  | parity (n : ℕ)
  | order (I : Type) [Fintype I] [Encodable I]

def TrialEvent.units : TrialEvent → ℕ
  | .move => 1
  | .unzip n => (n+2)^3
  | .parity n => n+2
  | @TrialEvent.order I t e => @orderTraffic I t e

theorem event_positive (a : TrialEvent) : 0 < a.units := by
  cases a <;> simp only [TrialEvent.units,orderTraffic] <;> positivity

variable {X : Type*} (step : X → TrialEvent × X)

/-- A path has exactly the sum of the event charges. -/
inductive EventPath : X → ℕ → X → Prop where
  | stay (x) : EventPath x 0 x
  | tick {x y z t a} (h : step x = (a,y)) (p : EventPath y t z) :
      EventPath x (a.units+t) z

variable {step} {x y z : X} {t u : ℕ}

theorem EventPath.join (p : EventPath step x t y) (q : EventPath step y u z) :
    EventPath step x (t+u) z := by
  induction p with
  | stay => simpa using q
  | tick h _ ih => rw [Nat.add_assoc]; exact .tick h (ih q)

theorem event_step (x : X) :
    EventPath step x (step x).1.units (step x).2 := by
  simpa only [Nat.add_zero] using
    (EventPath.tick (step := step) (x := x) (Prod.eta (step x)).symm (.stay _))

/-- Enumeration order can be chosen independently for each finite
table. A run uses only an enumeration of the table being read. -/
structure EnumPlan where
  equal (I : Type) [Fintype I] : DecidableEq I
  visit (I : Type) [Fintype I] : List I
  unique (I : Type) [Fintype I] : (visit I).Nodup
  covers (I : Type) [Fintype I] (i : I) : i ∈ visit I

noncomputable def anyPlan : EnumPlan where
  equal I _ := Classical.typeDecidableEq I
  visit I := (univ : Finset I).toList
  unique I := (univ : Finset I).nodup_toList
  covers _ _ i := mem_toList.mpr (mem_univ i)

theorem plan_sum (e : EnumPlan) {I : Type} [Fintype I] (p : I → ℕ) :
    ((e.visit I).map p).sum = ∑ i, p i := by
  classical
  have u : (e.visit I).toFinset = univ := by ext i; simp [e.covers]
  rw [← u,List.sum_toFinset _ (e.unique I)]

end SparseFO
