module
public import SparseFO.RackStreamPrice

@[expose] public section
open Function Finset
namespace SparseFO

def issueIndex (d : ℕ) := nextPrecision 2 (finer 1 d)

theorem issue_index (d : ℕ) :
    tolerance (issueIndex d) = issueSlack (tolerance d) := by
  rw [issueIndex,rate_step,half_rate,Nat.cast_ofNat]

def batchPrice (C A M : ℕ) := C*(M+1)^3+A*(C*(M+1)^2)

theorem batch_price {C A M : ℕ} {x y q : ℝ} {d : ℕ} (one : 1 ≤ x) (yp : 0 ≤ y)
    (sz : y ≤ M*x^(1+tolerance (issueIndex d))) (count : q ≤ A*x^(1+tolerance (finer 1 d))) :
    let z := tolerance (issueIndex d)
    C*y^(2+z)+q*(C*y^(1+z)) ≤ batchPrice C A M * x^(2+tolerance d) := by
  intro z
  have e : z = innerSlack 2 (tolerance (finer 1 d)) := by unfold z; rw [issueIndex,rate_step,Nat.cast_ofNat]
  have t := sum_batch_time (Nat.cast_nonneg A) (Nat.cast_nonneg C) (Nat.cast_nonneg M)
    one yp (tolerance_range (finer 1 d)).1 e sz count le_rfl le_rfl
  rw [half_rate,add_halves] at t
  have l : (M:ℝ)^(2+z) ≤ ((M:ℝ)+1)^3 := by
    have t := rate_power M 2 (issueIndex d)
    norm_num at t
    exact t
  have a : (M:ℝ)^(1+z) ≤ ((M:ℝ)+1)^2 := by
    have t := rate_power M 1 (issueIndex d)
    norm_num at t
    exact t
  apply t.trans
  simp only [batchPrice,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left l (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a (by positivity)) (by positivity)))
    (by have : 0 ≤ x := by linarith
        positivity)

variable {L : ℕ → Type} [ShelfKeys L] {w : ℕ} {T U : Type}
    [Fintype U] [Encodable U] (a : Fits L w) (R : GraphReader L T)
    (S : GraphReader (StepSymbol L T) U) (b : ℕ → ℕ) (d : ℕ) (h : WiredBounds L) (M : ℕ)

def issueQuote (i : ℕ) :=
  batchPrice (corePrice a R S b (issueIndex d) i) (askPrice a h (finer 1 d) i) M +
    ((labelList (UniversalSchedule a i)).length + 8)*(addrPrice a h d i+1)

def issueRate := ∑ i ∈ Icc 0 (cutNumber a h), issueQuote a R S b d h M i

variable [PagePlan]

theorem issue_rate (m n : ℕ) (Y W : Type) (v : Fin n ≃ W) (D : InputFamily L (m+1))
    (H : Facts T Unit Empty Y) (x : Fin m → Y) (G : Facts U Unit Empty W) (y : Option Y → W)
    (mem : NumericalTheory h _ (inputFamily D))
    (old : CorrectGraph H R (prefixReduct (openNext D)) x)
    (new : CorrectGraph G S (numericStep (openNext D) H x) y)
    (edge : BudgetGraph b (G.binary ())) (s : Simple (G.binary ()))
    (sz : (n:ℝ)+1 ≤ M*((↑(m+1:ℕ):ℝ)+2)^(1+tolerance (issueIndex d))) :
    ∃ r t, CompleteIssue a R S v G (y ∘ Option.map x ∘ finSuccEquiv m) D r t ∧
      (t:ℝ) ≤ issueRate a R S b d h M*((↑(m+1:ℕ):ℝ)+2)^(2+tolerance d) := by
  let c := shelfIndex L
  let i := codeIndex c a 0 (sendInput D)
  let C := corePrice a R S b (issueIndex d) i
  have f := code_index c a 0 D
  have le : i ≤ cutNumber a h := f.2 _ (cut_number a h mem)
  obtain ⟨t,ev,⟨u,resp⟩,bd⟩ := core_price a R S b (issueIndex d) i m n Y W v D H x G y old new edge s f
  refine ⟨_,_,⟨i,t,ev,rfl,rfl⟩,?_⟩
  have batch := batch_price (C := C) (d := d)
    (by linarith [Nat.cast_nonneg (α := ℝ) (m+1)]) (by positivity) sz
    (ask_price a h (finer 1 d) 0 D mem)
  let j := (labelList (UniversalSchedule a i)).length + 8
  have last := finish_estimate (b := j) (tolerance_range d).1 (addr_price a h d 0 D mem _ u resp)
  have wide : issueQuote a R S b d h M i ≤ issueRate a R S b d h M :=
    single_le_sum (f := issueQuote a R S b d h M) (fun _ _ => Nat.zero_le _)
      (mem_Icc.mpr ⟨Nat.zero_le _,le⟩)
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr wide) (by positivity))
  rw [issueWork,Nat.cast_add]
  conv => rhs; rw [issueQuote,Nat.cast_add,add_mul]
  apply add_le_add (bd.trans batch)
  rw [Nat.cast_mul,Nat.cast_add_one (addrPrice a h d i)]
  exact last

end SparseFO
