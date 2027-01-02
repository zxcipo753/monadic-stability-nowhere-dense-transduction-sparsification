module
public import SparseFO.LoopBounds

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} {I A U B X N : Type} {n : ℕ}

variable [Fintype I] [Fintype A] [Fintype U] [Fintype B] [Fintype N]
    [DecidableEq X] (H : FiniteTable X) (layout : LayoutCode A)
    (z : OutputCode I U B N) (e : CandidateOrder I A X n)

/-- Exhaustive tabulation, including cells whose candidate tags
will later be rejected. Each cell incurs one write in addition
to the visits to the formula tree. -/
def TableVisits :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ r : Cell I U B N,
    ((InspectCell H layout z e r i j).2 + 1)

def CellBudget (p : FormulaCode) : LoopBound := ⟨FormWeight p + 1,QuantDepth p⟩

def TableBudget (A : Type) [Fintype A] (z : OutputCode I U B N) : LoopBound :=
  let rows := CandidateBound I A
  rows.times (rows.times ((LoopBound.fixed (Fintype.card (Cell I U B N))).times
    (LoopBound.join (fun r => CellBudget (z r)))))

theorem loop_sum {J : Type} [Fintype J] {b d : LoopBound} {m : ℕ} (f : J → ℕ)
    (len : Fintype.card J ≤ b.atSize m) (h : ∀ i, f i ≤ d.atSize m) :
    (∑ i, f i) ≤ (b.times d).atSize m := by
  apply (sum_le_sum (s := univ) (fun i _ => h i)).trans
  rw [sum_const,card_univ,smul_eq_mul]
  exact loops_times len le_rfl

theorem table_visits : TableVisits H layout z e ≤ (TableBudget A z).atSize H.data.length := by
  have t : Fintype.card (Fin n) ≤ (CandidateBound I A).atSize H.data.length := by
    rw [Fintype.card_fin]
    exact row_budget H e
  refine loop_sum _ t (fun i => loop_sum _ t (fun j => loop_sum _
    (loops_fixed _ _) (fun r => loops_join (fun r => CellBudget (z r)) r ?_)))
  apply (Nat.add_le_add (check_cost H (z r) (Arguments layout (e i).2 (e j).2)) le_rfl).trans
  simp only [CellBudget,LoopBound.atSize,Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.one_le_pow _ _ (Nat.succ_pos _)) _

/-- Full squares for the earlier-representative comparisons and the
padded port adjacency matrix. All flags have a slot at every port. -/
def OutputLoops (n b u : ℕ) :=
  let v := n*(1+2*b)+1
  (n*n+n)+(v*v+v*u)

def OutputBudget (R : LoopBound) (b u : ℕ) :=
  let v := (R.times (.fixed (1+2*b))).plus (.fixed 1)
  ((R.times R).plus R).plus ((v.times v).plus (v.times (.fixed u)))

theorem output_loops {m : ℕ} {R : LoopBound} (w : n ≤ R.atSize m) (b u : ℕ) :
    OutputLoops n b u ≤ (OutputBudget R b u).atSize m := by
  have v := loops_plus (loops_times w (loops_fixed (1+2*b) m)) (loops_fixed 1 m)
  exact loops_plus (loops_plus (loops_times w w) w) (loops_plus (loops_times v v)
    (loops_times v (loops_fixed u m)))

def RenderVisits (u : ℕ) := TableVisits H layout z e + OutputLoops n (Fintype.card B) u

def RenderBudget (A : Type) [Fintype A] (z : OutputCode I U B N) (u : ℕ) :=
  (TableBudget A z).plus (OutputBudget (CandidateBound I A) (Fintype.card B) u)

theorem render_work (u : ℕ) :
    RenderVisits H layout z e u ≤ (RenderBudget A z u).atSize H.data.length :=
  loops_plus (table_visits H layout z e) (output_loops (row_budget H e) _ _)

end
end SparseFO
