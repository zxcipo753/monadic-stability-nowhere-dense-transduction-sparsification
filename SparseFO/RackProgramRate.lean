module
public import SparseFO.RackLowerRate

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} [ShelfKeys L] {K : Structures L} {k : ℕ}
    (a : Fits L (k+2)) (h : WiredBounds L) (d j : ℕ)

def childIssue (i : ℕ) :=
  let T := rackTags a j
  letI := extensionKeys L T
  let b := lower_fits (T := T) a
  let p := piecePrices (childPrices a h j)
  issueRate a (rackReader a j) (rackReader b i) (banNumber b p) d (piecePrices h)
    (childSpace a h (issueIndex d) j)

def lowerRate (price : RateLevel k) :=
  let T := rackTags a j
  letI := extensionKeys L T
  let b := lower_fits (T := T) a
  let p := piecePrices (childPrices a h j)
  tableRate a (piecePrices h) d j + (childTime a h d j price +
    ∑ i ∈ Icc 0 (cutNumber b p + 1), childIssue a h d j i)

variable [PagePlan]

theorem lower_rate (fin : ∀ X D, K X D → Finite X) (ok : Controls K h)
    {run : RackLevel k} {price : RateLevel k} (ih : RateLaw run price) :
    PricedStep a (childRound a run) K j d (lowerRate a h d j price) := by
  let T := rackTags a j
  let _ := extensionKeys L T
  let b := lower_fits (T := T) a
  let g := childPrices a h j
  let J := afterTag (UniversalSchedule a) K j
  let p := piecePrices g
  have q : Controls J g := child_bounds h fin ok
  let V := ∑ i ∈ Icc 0 (cutNumber b p+1), childIssue a h d j i
  intro m D mem H st
  obtain ⟨u,l,child,r,ct⟩ := child_time a h d j fin ok ih m D mem H st
  have mid := after_member mem st
  have low := numerical_memory p (piece_prices g q after_finite) mid
  have le := selected_number b p low r.1
  have edge : BudgetGraph (banNumber b p) (u.2.graph.binary ()) :=
    fun n => ban_number b p n low r
  have old := rack_read st
  have new := child_read old.1 (rack_read r)
  have s := (rack_graph mid r).2
  have sz := child_space a h (issueIndex d) j fin ok m D mem H st u r
  have pk := piece_prices h ok fin
  obtain ⟨o,t,e,z⟩ := issue_rate a (rackReader a j) (rackReader b u.1) (banNumber b p) d
    (piecePrices h) (childSpace a h (issueIndex d) j) _ _ _ _ (Equiv.refl _) D H.graph H.point
    u.2.graph _ (numerical_memory _ pk mem ⟨0⟩) old new edge s sz
  obtain ⟨fire,sound⟩ := issue_sound _ _ _ e
  refine ⟨o,tablePass a ⟨j,H⟩+(l+t),⟨u,l,t,child,fire,rfl⟩,sound,?_⟩
  have lim : childIssue a h d j u.1 ≤ V :=
    single_le_sum (f := childIssue a h d j) (fun _ _ => Nat.zero_le _)
      (mem_Icc.mpr ⟨Nat.zero_le _,le⟩)
  change (↑(tablePass a ⟨j,H⟩+(l+t):ℕ):ℝ) ≤
    (↑(tableRate a (piecePrices h) d j+(childTime a h d j price+V):ℕ):ℝ)*_
  rw [Nat.cast_add,Nat.cast_add]
  conv => rhs; rw [Nat.cast_add,Nat.cast_add,add_mul,add_mul]
  apply add_le_add (table_rate a _ d pk mem st)
  rw [show (↑(k+1:ℕ):ℝ)+2+tolerance d = k+3+tolerance d by push_cast; ring]
  refine add_le_add ct (z.trans ?_)
  exact mul_le_mul (Nat.cast_le.mpr lim) (Real.rpow_le_rpow_of_exponent_le
    (by linarith [Nat.cast_nonneg (α := ℝ) (m+1)]) (by linarith [Nat.cast_nonneg (α := ℝ) k]))
      (by positivity) (by positivity)

/-- All branches of the coefficient computation are finite sums indexed
by refuted numerical cutoffs. The recursive calls reduce the arity. -/
def programRate : (k : ℕ) → RateLevel k
  | 0 => fun _ _ a h d => seriesRate (k := 0) a (piecePrices h) (bottomRate a (piecePrices h) d)
  | k+1 => fun _ _ a h d => seriesRate a (piecePrices h) (fun j => lowerRate a h d j (programRate k))

theorem program_rate (k : ℕ) : RateLaw (rackProgram k) (programRate k) := by
  induction k with
  | zero =>
    intro L _ a K h d fin ok
    rw [rackProgram,programRate]
    exact series_rate (k := 0) a _ d (piece_prices h ok fin) _ _
      (bottom_rate _ d a (piece_prices h ok fin))
  | succ k ih =>
    intro L _ a K h d fin ok
    rw [rackProgram,programRate]
    exact series_rate a _ d (piece_prices h ok fin) _ _ (fun j => lower_rate a h d j fin ok ih)

end SparseFO
