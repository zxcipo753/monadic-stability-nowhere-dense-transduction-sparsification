module
public import SparseFO.HostTranslation
public import SparseFO.ColumnCost

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} {T P X Y : Type} {n k Q : ℕ}

def indexedMarks (e : Fin n ≃ Y) (G : Facts P Unit Empty Y) : MarkInput n P :=
  fun j i => decide (G.unary j (e i))

def indexedEdge (e : Fin n ≃ Y) (G : Facts P Unit Empty Y) : Fin n → Fin n → Prop :=
  fun i j => G.binary () (e i) (e j)

theorem indexed_truth (e : Fin n ≃ Y) (G : Facts P Unit Empty Y) (p : GraphQuestion P k)
    (v : Fin k → Fin n) :
    Sat (assignment (indexedEdge e G) (indexedMarks e G)) p v ↔ Sat G p (e ∘ v) := by
  induction p with
  | eq => exact e.injective.eq_iff.symm
  | unary => exact decide_eq_true_iff
  | binary b => cases b; exact Iff.rfl
  | bit z => exact z.elim
  | neg _ ih => exact not_congr (ih v)
  | conj _ _ ih jh => exact and_congr (ih v) (jh v)
  | ex p ih =>
    apply (exists_congr fun x => ih (Fin.cons x v)).trans
    have sub (x : Fin n) : e ∘ Fin.cons x v = Fin.cons (e x) (e ∘ v) := by
      funext i; cases i using Fin.cases <;> simp
    simp only [sub,Sat]
    constructor
    · exact fun ⟨x,t⟩ => ⟨e x,t⟩
    rintro ⟨y,t⟩
    exact ⟨e.symm y,by rwa [e.apply_symm_apply]⟩

def finishQuestion (p : GraphQuestion P 0) (g : MarkProgram n Q P) (a : MarkInput n P) :=
  if h : 0 < n then columnRun ⟨0,h⟩ g univ a ⟨0,h⟩ else emptyQuestion p

variable {K : ∀ X : Type, (X → X → Prop) → Prop}

/-- The program and distance tables are chosen before the marks. -/
theorem question_tables (nd : NowhereDense K) (p : GraphQuestion P 0)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ (Q : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (n : ℕ) (E : Fin n → Fin n → Prop), K _ E → ∀ s : Simple E,
      ∃ (W : ℕ → ℕ) (g : MarkProgram n Q P),
        OrderedTree s (Radius Q) (FreshRun E (3*Radius Q) univ) W ∧
        (W 1 : ℝ) ≤ C*((n:ℝ)+1)^(2+ε) ∧ (arrayWork g n : ℝ) ≤ C*((n:ℝ)+1)^(1+ε) ∧
        (∀ x₀ a, columnSteps x₀ g univ a ≤ 3*arrayWork g n) ∧
        ∀ a : MarkInput n P, finishQuestion p g a = true ↔ Sat (assignment E a) p Fin.elim0 := by
  obtain ⟨Q,F,b,t⟩ := graph_budget p Fin.elim0 (AtSlot false 0) (fun i => i.elim0)
  obtain ⟨C,c,v⟩ := marked_time nd b pos
  refine ⟨Q,C,c,?_⟩
  intro n E mem s
  obtain ⟨W,g,tree,fit,e,w,r⟩ := v n E mem s
  refine ⟨W,g,tree,w,r,fun x₀ a => by simpa using column_steps x₀ fit a,fun a => ?_⟩
  unfold finishQuestion
  split
  next h =>
    rw [column_univ _ fit]
    apply (e a ⟨0,h⟩ (fun _ => mem_univ _)).trans
    exact (t (layer s univ (fun j y => a j y = true)) (fun _ => mem_univ _) (fun _ => ⟨0,h⟩)).trans
      (iff_of_eq (congrArg (Sat (assignment E a) p) (funext fun i => i.elim0)))
  next h =>
    obtain rfl : n = 0 := by omega
    exact empty_question _ _ _

end
end SparseFO
