module
public import SparseFO.ListSubstitution

@[expose] public section
open Function Finset
namespace SparseFO

/-- The additional sentence is input zero. Each other input reads a
single indexed numerical reply and forms the corresponding exclusion. -/
abbrev OracleRules := ℕ → ℕ → FormulaCode

def OracleTheory (g : OracleRules) (b : ℕ → ℕ) (goal : FormulaCode) : ℕ → Option FormulaCode
  | 0 => some goal
  | j+1 => some (g j (b j))

def ProbeBound : ℕ → ℕ
  | 0 => 0
  | s+1 => max (ProbeBound s) (((Encodable.decode s : Option InstanceCode).map RuleIndex).getD 0)

theorem oracle_agreement (g : OracleRules) (b d : ℕ → ℕ) (goal : FormulaCode)
    (s : ℕ) (agree : ∀ i < ProbeBound s, b i = d i) :
    CheckPrefix (GroundTest (OracleTheory g b goal)) s =
    CheckPrefix (GroundTest (OracleTheory g d goal)) s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [ProbeBound] at agree
    rw [CheckPrefix,CheckPrefix,ih (fun i t => agree i (lt_of_lt_of_le t (le_max_left _ _)))]
    cases e : (Encodable.decode s : Option InstanceCode) with
    | none => rfl
    | some z =>
      rw [e] at agree
      cases z <;> try rfl
      case input j =>
        cases j with
        | zero => rfl
        | succ j =>
          have a := agree j (lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _))
          simp only [Option.map_some,GroundTest,OracleTheory,a]

def StageHit (g : OracleRules) (b : ℕ → ℕ) (goals : ℕ → FormulaCode) (s : ℕ) :=
  let p := Nat.unpair s
  SearchFails (OracleTheory g b (goals p.1)) p.2

def StageLimit (s : ℕ) := (range (s+1)).sup fun t => ProbeBound (Nat.unpair t).2

def RecordedRun (g : OracleRules) (b : ℕ → ℕ) (goals : ℕ → FormulaCode) (s : ℕ) :=
  ((List.range (s+1)).find? (StageHit g b goals)).map (fun t => (Nat.unpair t).1)

theorem find_replay {p q : ℕ → Bool} {l : List ℕ} (e : ∀ t ∈ l, p t = q t) :
    l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.find?_cons,e i List.mem_cons_self,ih (fun t h => e t (List.mem_cons_of_mem _ h))]

theorem stage_replay (g : OracleRules) (b d : ℕ → ℕ) (goals : ℕ → FormulaCode)
    (s : ℕ) (agree : ∀ i < StageLimit s, b i = d i) :
    RecordedRun g b goals s = RecordedRun g d goals s := by
  have same (t) (mem : t ∈ List.range (s+1)) : StageHit g b goals t = StageHit g d goals t := by
    have le : ProbeBound (Nat.unpair t).2 ≤ StageLimit s :=
      le_sup (f := fun t => ProbeBound (Nat.unpair t).2) (mem_range.mpr (List.mem_range.mp mem))
    simp only [StageHit,SearchFails]
    rw [oracle_agreement g b d _ _ (fun i lt => agree i (lt_of_lt_of_le lt le))]
  unfold RecordedRun
  exact congrArg _ (find_replay same)

theorem stage_sound (g : OracleRules) (b : ℕ → ℕ) (goals : ℕ → FormulaCode)
    {s k : ℕ} (hit : RecordedRun g b goals s = some k) :
    ¬ HasModel (OracleTheory g b (goals k)) := by
  unfold RecordedRun at hit
  obtain ⟨j,p,rfl⟩ := Option.map_eq_some_iff.mp hit
  have yes : StageHit g b goals j = true := List.find?_some p
  exact (ground_refutation _).mpr ⟨(Nat.unpair j).2,yes⟩

theorem stage_complete (g : OracleRules) (b : ℕ → ℕ) (goals : ℕ → FormulaCode)
    (success : ∃ k, ¬ HasModel (OracleTheory g b (goals k))) :
    ∃ s k, RecordedRun g b goals s = some k := by
  obtain ⟨k,h⟩ := success
  obtain ⟨n,e⟩ := (ground_refutation _).mp h
  let s := Nat.pair k n
  have ok : StageHit g b goals s = true := by simp only [StageHit,s,Nat.unpair_pair]; exact e
  refine ⟨s,?_⟩
  unfold RecordedRun
  cases q : (List.range (s+1)).find? (StageHit g b goals) with
  | none =>
    have bad := List.find?_eq_none.mp q s (List.mem_range.mpr (Nat.lt_succ_self _))
    simp [ok] at bad
  | some j => exact ⟨_,rfl⟩

theorem oracle_search (g : OracleRules) (b : ℕ → ℕ) (goals : ℕ → FormulaCode)
    (success : ∃ k, ¬ HasModel (OracleTheory g b (goals k))) :
    ∃ s k, ∀ d, (∀ i < StageLimit s, b i = d i) →
      RecordedRun g d goals s = some k ∧ ¬ HasModel (OracleTheory g d (goals k)) := by
  obtain ⟨s,k,hit⟩ := stage_complete g b goals success
  refine ⟨s,k,?_⟩
  intro d same
  rw [stage_replay g b d goals s same] at hit
  exact ⟨hit,stage_sound g d goals hit⟩

end SparseFO
