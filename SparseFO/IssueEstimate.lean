module
public import SparseFO.IssueCore

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} [ShelfKeys L] {w m n : ℕ} {T U W : Type}
    [Fintype U] [Encodable U] (a : Fits L w) (R : GraphReader L T)
    (S : GraphReader (StepSymbol L T) U)
    {J : ∀ X : Type, (X → X → Prop) → Prop} {K : Structures L}

theorem bounded_entry {k : ℕ} {B : ℕ → ℝ} (h : ∀ i, 0 ≤ B i) {i : ℕ} (le : i ≤ k) :
    B i ≤ ∑ j ∈ Icc 0 k, B j :=
  single_le_sum (f := B) (fun j _ => h j) (mem_Icc.mpr ⟨Nat.zero_le _,le⟩)

theorem finish_estimate {b m d : ℕ} {A ε : ℝ} (p : 0 < ε)
    (h : (d:ℝ) ≤ A*((m:ℝ)+2)^(2+ε)) :
    (↑(b*(d+1):ℕ):ℝ) ≤ b*(A+1)*((m:ℝ)+2)^(2+ε) := by
  rw [Nat.cast_mul,Nat.cast_add_one,mul_assoc,add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add h (Real.one_le_rpow
    (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity))) (by positivity)

variable [PagePlan]

def CompleteIssue (v : Fin n ≃ W) (G : Facts U Unit Empty W) (z : Fin (m+1) → W)
    (D : InputFamily L (m+1)) (r : RackOutput a (m+1)) (d : ℕ) :=
  ∃ i t, IssueEvidence a R S v G z D i t ∧ r = issueResult a R S v G z i ∧
    d = issueWork a R S v G z i t

theorem issue_sound {v : Fin n ≃ W} {G : Facts U Unit Empty W} {z : Fin (m+1) → W}
    {D : InputFamily L (m+1)} {r : RackOutput a (m+1)} {d : ℕ}
    (h : CompleteIssue a R S v G z D r d) :
    Fired a R S v G z r d ∧ Represents a D r := by
  obtain ⟨i,t,h,rfl,rfl⟩ := h
  exact ⟨⟨i,t,h.2.2.1,rfl,rfl⟩,issue_result _ _ _ _ _ _ D i t h⟩

noncomputable abbrev issueSlack (ε : ℝ) := innerSlack 2 (ε/2)

theorem issue_estimate (fin : ∀ X D, K X D → Finite X) (low : HalfStable K)
    (nd : NowhereDense J) {ε M : ℝ} (p : 0 < ε) (b : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m n (Y W : Type) (v : Fin n ≃ W) (D : InputFamily L (m+1))
      (H : Facts T Unit Empty Y) (x : Fin m → Y) (G : Facts U Unit Empty W) (y : Option Y → W),
      K _ (inputFamily D) →
      CorrectGraph H R (prefixReduct (openNext D)) x →
      CorrectGraph G S (numericStep (openNext D) H x) y →
      J _ (G.binary ()) → Simple (G.binary ()) →
      (n:ℝ)+1 ≤ M*((↑(m+1:ℕ):ℝ)+2)^(1+issueSlack ε) →
      ∃ r d, CompleteIssue a R S v G (y ∘ Option.map x ∘ finSuccEquiv m) D r d ∧
        (d:ℝ) ≤ C*((↑(m+1:ℕ):ℝ)+2)^(2+ε) := by
  have hp := half_pos p
  have δ := (inner_slack (by norm_num : (1:ℝ) ≤ 2) hp).1
  let c := shelfIndex L
  obtain ⟨g,sub⟩ := stable_envelope (half_to_bounds fin low)
  obtain ⟨k,good⟩ := scheduled_description a g
  obtain ⟨A,ap,qs⟩ := interval_schedule c a fin low hp
  obtain ⟨B,bp,ad⟩ := address_growth c a fin low p
  choose C nn run using fun i => issue_core a R S nd i δ
  let L₁ (i : ℕ) := (labelList (UniversalSchedule a i)).length + 8
  let price (i : ℕ) := C i*M^(2+issueSlack ε) + A*(C i*M^(1+issueSlack ε)) + L₁ i*(B+1)
  have nn' (i) : 0 ≤ price i := by have := nn i; unfold price; positivity
  refine ⟨∑ j ∈ Icc 0 k, price j,sum_nonneg (fun j _ => nn' j),?_⟩
  intro m n Y W v D H x G y mem old new edge s sz
  let i := codeIndex c a 0 (sendInput D)
  have f := code_index c a 0 D
  have le : i ≤ k := f.2 k (good _ _ (sub _ _ ⟨0⟩ mem))
  let z := y ∘ Option.map x ∘ finSuccEquiv m
  obtain ⟨t,ev,⟨u,resp⟩,bd⟩ := run i m n Y W v D H x G y old new edge s f
  refine ⟨_,_,⟨i,t,ev,rfl,rfl⟩,?_⟩
  have h := sum_batch_time ap (nn i) b (by linarith [Nat.cast_nonneg (α := ℝ) (m+1)])
    (by positivity) hp rfl sz (qs _ 0 D mem) (a := C i*((n:ℝ)+1)^(2+issueSlack ε))
    (b := (prefixQueries c a 0 D:ℝ)*(C i*((n:ℝ)+1)^(1+issueSlack ε))) le_rfl le_rfl
  rw [add_halves] at h
  have l := finish_estimate (b := L₁ i) p (ad _ 0 D mem _ u resp)
  apply le_trans _ (mul_le_mul_of_nonneg_right (bounded_entry nn' le) (by positivity))
  dsimp only [price]
  rw [issueWork,Nat.cast_add,add_mul]
  exact add_le_add (bd.trans h) l

end SparseFO
