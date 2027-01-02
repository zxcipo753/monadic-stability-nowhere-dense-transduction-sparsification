module
public import SparseFO.RackGuard
public import SparseFO.RackIssue
public import SparseFO.RackChild

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} [ShelfKeys L] {w m n : ℕ} {T U W : Type}
    [Fintype U] [Encodable U] (a : Fits L w) (R : GraphReader L T)
    (S : GraphReader (StepSymbol L T) U)
    {J : ∀ X : Type, (X → X → Prop) → Prop}

variable [PagePlan]

noncomputable def issueBase (v : Fin n ≃ W) (G : Facts U Unit Empty W) (z : Fin (m+1) → W)
    (i t : ℕ) :=
  t + issueTime a R S v G z i + hitWork (UniversalSchedule a i) 0
    (paidRows _ (issueBank a R S v G z i))

theorem issue_core (nd : NowhereDense J) (i : ℕ) {δ : ℝ} (p : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m n (Y W : Type) (v : Fin n ≃ W) (D : InputFamily L (m+1))
      (H : Facts T Unit Empty Y) (x : Fin m → Y) (G : Facts U Unit Empty W) (y : Option Y → W),
      CorrectGraph H R (prefixReduct (openNext D)) x →
      CorrectGraph G S (numericStep (openNext D) H x) y →
      J _ (G.binary ()) → Simple (G.binary ()) →
      FirstPass (UniversalSchedule a) (inputFamily D) i →
      let z := y ∘ Option.map x ∘ finSuccEquiv m
      let A := UniversalSchedule a i
      let c := shelfIndex L
      ∃ t, IssueEvidence a R S v G z D i t ∧
        (∃ B, Responds (tapeModel c (issueTape D) 0) (rowQuestions A)
          (paidRows A (issueBank a R S v G z i)) B) ∧
        (issueBase a R S v G z i t:ℝ) ≤ C*((n:ℝ)+1)^(2+δ) +
          queryCount A c (issueTape D) 0 i * (C*((n:ℝ)+1)^(1+δ)) := by
  let F := UniversalSchedule a i
  obtain ⟨A,ap,g⟩ := numeric_guard R S a (testNumbers U) nd p i
  obtain ⟨B,bp,b⟩ := mount_bank (rowFeed F R S (numericLayout L))
    (windowNumbers U F) (rowQuestions F) nd p
  refine ⟨A+B+1,by positivity,?_⟩
  intro m n Y W v D H x G y old new mem s first z _ c
  let _ : Finite W := Finite.of_injective _ v.symm.injective
  have eq : Nat.card W = n := (Nat.card_congr v.symm).trans (Nat.card_fin _)
  obtain ⟨_,front,finish⟩ := g _ _ _ _ (inputFamily D) (finSuccEquiv m)
    H x G y old new mem s i le_rfl first
  rw [eq] at finish
  have read := fun u => numeric_child R S (wireRequest F u) (inputFamily D)
    (finSuccEquiv m) H x G y old new
  have inj : Injective z := new.1.comp ((step_inj old.1).comp (finSuccEquiv _).injective)
  obtain ⟨tr,d,ok⟩ := b _ n W v (inputFamily D) G z inj read mem s
  obtain ⟨t,run,share,bt⟩ := mount_trace v G z _ _ _ _ _ tr (finish n v)
  have e : tapeModel c (issueTape D) 0 = inputFamily D := load_correct c 0 D
  let r := issueBank a R S v G z i
  have onTape : Responds (tapeModel c (issueTape D) 0) (rowQuestions F) r
      (B*((n:ℝ)+1)^(1+δ)) := e.symm ▸ ok
  obtain ⟨l,ledger,bl⟩ := row_ledger F c (issueTape D) 0 r i (by positivity) onTape
  have el : l = hitWork F 0 (paidRows F r) := ledger.2.2.2.1
  subst l
  refine ⟨t,⟨first,front,run,share,ledger⟩,⟨_,paid_rows F c _ _ r onTape⟩,?_⟩
  rw [issueBase,Nat.cast_add,Nat.cast_add]
  apply add_le_add
  · apply (add_le_add bt d).trans
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  apply bl.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_mul (A+B),one_mul,add_mul]
  linarith [Real.one_le_rpow (by simp : 1 ≤ (n:ℝ)+1) (by positivity : 0 ≤ 1+δ),
    mul_nonneg ap (by positivity : (0:ℝ) ≤ ((n:ℝ)+1)^(1+δ))]

end SparseFO
