module
public import SparseFO.MarkedTime

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {P : Type} {k n : ℕ}

abbrev GraphQuestion (P : Type) (k : ℕ) := Sentence P Unit Empty k

def graphFacts (G : Canvas P) : Facts P Unit Empty G.X := ⟨G.color,fun _ => G.E,Empty.elim⟩

theorem graph_budget (p : GraphQuestion P k) (u : Fin k → ℕ) (U : Finset ℕ)
    (mem : ∀ j, u j ∈ U) :
    ∃ q F, Budget (InputInk P) q U F ∧ ∀ G : Canvas P, (∀ x, G.live x) →
      ∀ a, Full F G a ↔ Sat (graphFacts G) p (a ∘ u) := by
  induction p generalizing U with
  | eq i j => exact ⟨0,_,.enlarge (insert_subset (mem i) (singleton_subset_iff.mpr (mem j)))
      .eq,fun _ _ _ => Iff.rfl⟩
  | unary m i => exact ⟨0,_,.enlarge (singleton_subset_iff.mpr (mem i))
      (.mark (M := fun G => G.color m) ⟨m,rfl⟩),fun _ _ _ => Iff.rfl⟩
  | binary _ i j => exact ⟨0,_,.enlarge (insert_subset (mem i) (singleton_subset_iff.mpr (mem j)))
      .adj,fun _ _ _ => Iff.rfl⟩
  | bit m => exact m.elim
  | neg _ ih =>
    obtain ⟨q,F,b,t⟩ := ih u U mem
    exact ⟨q,_,.neg b,fun G h a => not_congr (t G h a)⟩
  | conj _ _ ih jh =>
    obtain ⟨q,F,b,t⟩ := ih u U mem
    obtain ⟨r,Y,c,g⟩ := jh u U mem
    exact ⟨max q r,_,budget_and (budget_raise b (fun _ => id) (le_max_left _ _))
      (budget_raise c (fun _ => id) (le_max_right _ _)),fun G h a => and_congr (t G h a) (g G h a)⟩
  | @ex k p ih =>
    let z := U.sup id + 1
    have lt (x) (m : x ∈ U) : x < z := Nat.lt_succ_of_le (le_sup (f := id) m)
    have free : z ∉ U := fun h => (lt z h).false
    let v : Fin (k+1) → ℕ := Fin.cons z u
    have sub (j) : v j ∈ insert z U := by
      cases j using Fin.cases with
      | zero => exact mem_insert_self _ _
      | succ j => simp [v,mem j]
    obtain ⟨q,F,b,t⟩ := ih v _ sub
    refine ⟨q+1,_,.ex free b,fun G h a => ?_⟩
    rw [Full,Quantify,Sat]
    apply exists_congr
    intro y
    have e : update a z y ∘ v = Fin.cons y (a ∘ u) := by
      funext j
      cases j using Fin.cases with
      | zero => simp [v]
      | succ j => simp [v,update_of_ne (lt _ (mem j)).ne]
    exact (and_iff_right (h y)).trans ((t G h _).trans (iff_of_eq (congrArg (Sat _ p) e)))

def assignment (E : Fin n → Fin n → Prop) (a : MarkInput n P) : Facts P Unit Empty (Fin n) :=
  ⟨fun j y => a j y = true,fun _ => E,Empty.elim⟩

def emptyQuestion : {j : ℕ} → GraphQuestion P j → Bool
  | _,.neg p => !emptyQuestion p
  | _,.conj p q => emptyQuestion p && emptyQuestion q
  | _,_ => false

theorem empty_question (D : Facts P Unit Empty (Fin 0)) (p : GraphQuestion P k)
    (u : Fin k → Fin 0) : emptyQuestion p = true ↔ Sat D p u := by
  induction p with
  | eq i _ | unary _ i | binary _ i _ => exact (u i).elim0
  | bit z => exact z.elim
  | neg _ ih => simp [emptyQuestion,Sat,← ih]
  | conj _ _ ih jh => simp [emptyQuestion,Sat,← ih,← jh]
  | ex => simp [emptyQuestion,Sat]

variable {K : ∀ X : Type, (X → X → Prop) → Prop}

theorem unary_program (nd : NowhereDense K) (p : GraphQuestion P 1)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ (Q : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (n : ℕ) (E : Fin n → Fin n → Prop), K _ E → Simple E →
      ∃ g : MarkProgram n Q P, (arrayWork g n : ℝ) ≤ C*((n:ℝ)+1)^(1+ε) ∧
      ∀ (a : MarkInput n P) x, runMarks g a x = true ↔ Sat (assignment E a) p (fun _ => x) := by
  obtain ⟨Q,F,b,t⟩ := graph_budget p (fun _ => 0) (AtSlot true 0) (fun _ => by simp [AtSlot])
  obtain ⟨C,c,v⟩ := marked_time nd b pos
  refine ⟨Q,C,c,?_⟩
  intro n E mem s
  obtain ⟨_,g,_,_,e,_,w⟩ := v n E mem s
  exact ⟨g,w,fun a x => (e a x (fun _ => mem_univ _)).trans
    (t (layer s univ (fun j y => a j y = true)) (fun _ => mem_univ _) (fun _ => x))⟩

theorem sentence_program (nd : NowhereDense K) (p : GraphQuestion P 0)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ (Q : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (n : ℕ) (E : Fin n → Fin n → Prop), K _ E → Simple E →
      ∃ g : MarkProgram n Q P, (arrayWork g n : ℝ) ≤ C*((n:ℝ)+1)^(1+ε) ∧
      ∀ a : MarkInput n P, (if h : 0 < n then runMarks g a ⟨0,h⟩ else emptyQuestion p) = true ↔
        Sat (assignment E a) p Fin.elim0 := by
  obtain ⟨Q,F,b,t⟩ := graph_budget p Fin.elim0 (AtSlot false 0) (fun i => i.elim0)
  obtain ⟨C,c,v⟩ := marked_time nd b pos
  refine ⟨Q,C,c,?_⟩
  intro n E mem s
  obtain ⟨_,g,_,_,e,_,w⟩ := v n E mem s
  refine ⟨g,w,fun a => ?_⟩
  split
  next h =>
    apply (e a ⟨0,h⟩ (fun _ => mem_univ _)).trans
    exact (t (layer s univ (fun j y => a j y = true)) (fun _ => mem_univ _) (fun _ => ⟨0,h⟩)).trans
      (iff_of_eq (congrArg (Sat (assignment E a) p) (funext fun i => i.elim0)))
  next h =>
    obtain rfl : n = 0 := by omega
    exact empty_question _ _ _

end
end SparseFO
