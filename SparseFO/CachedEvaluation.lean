module
public import SparseFO.RepeatedTables

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {n k : ℕ} {P : Type} {E : Fin n → Fin n → Prop}

def cachedRun (p : GraphQuestion P k) (s : Simple E) :
    MarkInput n P → (Fin k → Fin n) → Bool :=
  if t : 0 < n then
    let g := emitQuestion p
    let H := emptyHistory E (Radius g.1) univ
    let run := cacheRows s ⟨0,t⟩ (g.2 (cachedDepth s H)) H
    fun a =>
      let v := run a
      fun b => v (if e : 0 < k then b ⟨0,e⟩ else ⟨0,t⟩)
  else let b := emptyQuestion p
       fun _ _ => b

theorem cached_run (p : GraphQuestion P k) (s : Simple E) : cachedRun p s = addressRun p s := by
  rw [cachedRun,addressRun]
  split
  · simp only [cached_depth,cache_rows]
  rfl

def materialize (p : GraphQuestion P k) (fee : ℕ → ℕ) (s : Simple E) :=
  let g := emitQuestion p
  let H := FreshRun E (3*Radius g.1) univ
  let d := rankDepth s H
  let b := callWidth p fee d
  let r := g.2 d
  fee d + graphPass s g.1 (b-2) H + tableRepeats s (b-2) r H +
    b^2*((n+1)*(rowPositions s r H + 1))

theorem material_space (b f r pass t x : ℕ) (wide : 20+f+r ≤ b) (one : 0 < x)
    (rep : t ≤ r*pass) :
    f+pass+t+b^2*x ≤ b^3*(pass+x) := by
  rw [mul_add]
  have z : b ≤ b^2 := by nlinarith
  have y : b^2+b ≤ b^3 := by nlinarith [Nat.mul_le_mul_right (b^2) wide]
  have u : pass+t ≤ b^3*pass := by
    apply (Nat.add_le_add_left rep _).trans
    rw [← one_add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have m : f+b^2*x ≤ b^3*x := by
    apply (Nat.add_le_add (Nat.le_mul_of_pos_right f one) le_rfl).trans
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

theorem material_cost (p : GraphQuestion P k) (fee : ℕ → ℕ) (s : Simple E) :
    materialize p fee s ≤ allocationSteps p fee s := by
  let g := emitQuestion p
  let H := FreshRun E (3*Radius g.1) univ
  let d := rankDepth s H
  let b := callWidth p fee d
  exact material_space b (fee d) (recipeSize (g.2 d)) _ _ _
    (Nat.le_add_right _ _) (by positivity) (table_repeats s (b-2) (g.2 d) H)

theorem cached_evaluation (p : GraphQuestion P k) (small : k ≤ 1) :
    (∀ n (E : Fin n → Fin n → Prop) (s : Simple E) a b,
      cachedRun p s a b = true ↔ Sat (assignment E a) p b) ∧
    ∀ fee K, NowhereDense K → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → ∀ s : Simple E,
        let width := cellWidth p fee s
        ((materialize p fee s * width:ℕ):ℝ) ≤ C*((n:ℝ)+1)^(2+ε) ∧
        ∀ a, ((markingSteps p fee s a * width:ℕ):ℝ) ≤ C*((n:ℝ)+1)^(1+ε) := by
  refine ⟨fun _ _ s a b => ?_,?_⟩
  · rw [cached_run]; exact address_correct p small s a b
  intro fee K nd ε pos
  obtain ⟨C,c,t⟩ := timed_evaluator p small fee nd pos
  refine ⟨C,c,?_⟩
  intro n E mem s
  obtain ⟨u,v⟩ := t n E mem s
  exact ⟨(Nat.cast_le.mpr (Nat.mul_le_mul_right _ (material_cost p fee s))).trans u,v⟩

end
end SparseFO
