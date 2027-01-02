module
public import SparseFO.RackGuardPrice

@[expose] public section
open Function Finset
namespace SparseFO

variable [PagePlan]

variable {L : ℕ → Type} [ShelfKeys L] {w : ℕ} {T U : Type}
    [Fintype U] [Encodable U] (a : Fits L w) (R : GraphReader L T)
    (S : GraphReader (StepSymbol L T) U) (b : ℕ → ℕ) (d : ℕ)

theorem core_price (i : ℕ) : ∀ m n (Y W : Type) (v : Fin n ≃ W) (D : InputFamily L (m+1))
      (H : Facts T Unit Empty Y) (x : Fin m → Y) (G : Facts U Unit Empty W) (y : Option Y → W),
      CorrectGraph H R (prefixReduct (openNext D)) x →
      CorrectGraph G S (numericStep (openNext D) H x) y →
      BudgetGraph b (G.binary ()) → Simple (G.binary ()) →
      FirstPass (UniversalSchedule a) (inputFamily D) i →
      let z := y ∘ Option.map x ∘ finSuccEquiv m
      let A := UniversalSchedule a i
      let c := shelfIndex L
      ∃ t, IssueEvidence a R S v G z D i t ∧
        (∃ B, Responds (tapeModel c (issueTape D) 0) (rowQuestions A)
          (paidRows A (issueBank a R S v G z i)) B) ∧
        (issueBase a R S v G z i t:ℝ) ≤ corePrice a R S b d i*((n:ℝ)+1)^(2+tolerance d) +
          queryCount A c (issueTape D) 0 i * (corePrice a R S b d i*((n:ℝ)+1)^(1+tolerance d)) := by
  let F := UniversalSchedule a i
  let δ := tolerance d
  have p := (tolerance_range d).1
  let A : ℝ := guardPrice a R S b d i
  let B : ℝ := bankPrice a R S b d i
  have ap : 0 ≤ A := Nat.cast_nonneg _
  have bp : 0 ≤ B := Nat.cast_nonneg _
  have eqC : (corePrice a R S b d i:ℝ) = A+B+1 := by rw [corePrice,Nat.cast_add_one,Nat.cast_add]
  intro m n Y W v D H x G y old new mem s first z _ c
  let _ : Finite W := Finite.of_injective _ v.symm.injective
  have eq : Nat.card W = n := (Nat.card_congr v.symm).trans (Nat.card_fin _)
  obtain ⟨_,front,finish⟩ := guard_price a R S b d _ _ _ _ (inputFamily D) (finSuccEquiv m)
    H x G y old new mem s i first
  rw [eq] at finish
  have read := fun u => numeric_child R S (wireRequest F u) (inputFamily D)
    (finSuccEquiv m) H x G y old new
  have inj : Injective z := new.1.comp ((step_inj old.1).comp (finSuccEquiv _).injective)
  obtain ⟨tr,setup,ok⟩ := mount_quote b d (rowFeed F R S (numericLayout L))
    (windowNumbers U F) (rowQuestions F) _ n W v (inputFamily D) G z inj read mem s
  obtain ⟨t,run,share,bt⟩ := mount_trace v G z _ _ _ _ _ tr (finish n v)
  have e : tapeModel c (issueTape D) 0 = inputFamily D := load_correct c 0 D
  let r := issueBank a R S v G z i
  have onTape : Responds (tapeModel c (issueTape D) 0) (rowQuestions F) r
      (B*((n:ℝ)+1)^(1+tolerance d)) := by
    rw [e]
    unfold B bankPrice
    rw [Nat.cast_add_one]
    exact ok
  obtain ⟨l,ledger,bl⟩ := row_ledger F c (issueTape D) 0 r i (by positivity) onTape
  have el : l = hitWork F 0 (paidRows F r) := ledger.2.2.2.1
  subst l
  refine ⟨t,⟨first,front,run,share,ledger⟩,⟨_,paid_rows F c _ _ r onTape⟩,?_⟩
  rw [issueBase,Nat.cast_add,Nat.cast_add,eqC]
  apply add_le_add
  · have setup' : (issueTime a R S v G z i:ℝ) ≤ B*((n:ℝ)+1)^(2+δ) := by
      unfold B bankPrice
      rw [Nat.cast_add_one]
      exact setup
    apply (add_le_add bt setup').trans
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  apply bl.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_mul (A+B),one_mul,add_mul]
  linarith [Real.one_le_rpow (by simp : 1 ≤ (n:ℝ)+1) (by positivity : 0 ≤ 1+tolerance d),
    mul_nonneg ap (by positivity : (0:ℝ) ≤ ((n:ℝ)+1)^(1+tolerance d))]

end SparseFO
