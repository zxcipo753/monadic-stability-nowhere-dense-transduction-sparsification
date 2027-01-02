module
public import SparseFO.UnrollPorts

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] {m w : ℕ}
    {α : Type}

def emitJobs (f : α → Request L m × ℕ) : List α → List Pulse × ℕ
  | [] => ([],0)
  | i::l =>
    let r := emitJobs f l
    let s := f i
    let u := emitGate s.1 (.emit::r.1)
    (u.1,s.2 + u.2 + r.2 + 3)

theorem emit_jobs (f : α → Request L m × ℕ) (l : List α) :
    let g := emitBatch (fun i => (f i).1) l
    (emitJobs f l).1 = g.1 ∧ (emitJobs f l).2 = (l.map fun i => (f i).2).sum + g.2 := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih =>
    simp only [emitJobs,emitBatch,List.map_cons,List.sum_cons,ih.1,ih.2]
    exact ⟨trivial,by omega⟩

variable [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    (c : SymbolIndex L) (a : Fits L w) (x : Fin m)

def produceTest (i : ℕ) :=
  let g := unrollForm c x (installed (trialOps (UniversalSchedule a i) c)) []
  let t := emitGate g.1 []
  (t.1,g.2+t.2)

def testLimit (i : ℕ) :=
  let f := generatedPrefix c a i
  (evalBudget (recordsBound c w) f).plus ((buildFactor L w).times (formulaPlan L w f))

theorem produce_test (i : ℕ) :
    (produceTest c a x i).1 = (trialBuild c a x i).1 ∧
    programWork (produceTest c a x i) ≤ (testLimit c a i).atSize m := by
  have h := (trial_build c a x i).2
  have e := unroll_cost c x a (installed (trialOps (UniversalSchedule a i) c)) []
  have d : installed (trialOps (UniversalSchedule a i) c) = generatedPrefix c a i :=
    (trial_ops _ _).1
  have b := loops_plus e h
  simp only [produceTest,trialBuild,programWork,(unroll_form _ _ _ _).1,Nat.add_assoc,testLimit] at b ⊢
  rw [d] at b ⊢
  exact ⟨trivial,b⟩

variable [Fintype (L 0)] [Encodable (L 0)] (G : SchemeData L) [SchemeWiring G]

def producePage (i : ℕ) := emitJobs (unrollPort G c x) (portOrder G m i)

def outputLimit (w i : ℕ) :=
  ((portCountPlan G i).times (jobPlan G c w)).plus
    ((buildFactor L w).times (pagePlan G c w i))

include a in
omit [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)] in
theorem produce_page (i : ℕ) :
    (producePage c x G i).1 = (pageBuild c x G i).1 ∧
    programWork (producePage c x G i) ≤ (outputLimit c G w i).atSize m := by
  have h := emit_jobs (unrollPort G c x) (portOrder G m i)
  simp only [unroll_port] at h
  have u := (list_ceiling (portOrder G m i) _ _ (job_plan G c x a)).trans
    (loops_times (port_count_plan G m i) le_rfl)
  have t := loops_plus u (page_build c a x G i).2
  refine ⟨h.1,?_⟩
  rw [programWork,producePage,h.1,h.2,Nat.add_assoc]
  exact t

end SparseFO
