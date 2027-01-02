module
public import SparseFO.MarkedTime
public import SparseFO.TreeAccess
public import SparseFO.ColumnCost

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {P : Type} {Q i : ℕ} {u : Bool} {F : GTest P}

abbrev Installed (P : Type) (Q : ℕ) :=
  ∀ n (E : Fin n → Fin n → Prop), Simple E → MarkProgram n Q P

def measuredBoard {n : ℕ} {E : Fin n → Fin n → Prop} (s : Simple E) (Q : ℕ) :
    MarkBoard Q 0 (orderedDepth s (FreshRun E (3*Radius Q) univ)) :=
  ⟨n,E,s,univ,_,le_rfl,_,ordered_volume s _ n (by simp)⟩

def TracksInput (F : GTest P) (u : Bool) (g : Installed P Q) (c : ℕ → ℕ) :=
  ∀ n (E : Fin n → Fin n → Prop) (s : Simple E),
    let H := FreshRun E (3*Radius Q) univ
    let d := orderedDepth s H
    let W := orderedVolume s (Radius Q) n H
    FitsRows (g n E s) univ u ∧ ExactAnswers s univ u F (g n E s) ∧
      arrayWork (g n E s) n ≤ c d*(W 0+1)

/-- Select once per test, for every finite graph. No class, depth
limit, sparsity bound or desired running time is a parameter. -/
theorem uniform_scans (test : Budget (InputInk P) Q (AtSlot u i) F) :
    ∃ (g : Installed P Q) (c : ℕ → ℕ), TracksInput F u g c := by
  choose c bound using fun d => scan_formula (resolve_all Q 0 d) test
  choose g fit rate using fun (n : ℕ) (E : Fin n → Fin n → Prop) (s : Simple E) =>
    bound _ (measuredBoard s Q)
  refine ⟨g,c,?_⟩
  intro n E s H d W
  refine ⟨(fit n E s).1,fun a => (fit n E s).2 a (fun j y => a j y = true)
    (fun _ _ _ => Iff.rfl),?_⟩
  have m : arrayWork (g n E s) (univ : Finset (Fin n)).card ≤ c d*(W 0+1) := rate n E s
  rwa [card_univ,Fintype.card_fin] at m

variable {K : ∀ X : Type, (X → X → Prop) → Prop}

theorem uniform_work {g : Installed P Q} {c : ℕ → ℕ} (t : TracksInput F u g c)
    (nd : NowhereDense K) {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → ∀ s : Simple E,
      (arrayWork (g n E s) n:ℝ) ≤ C*((n:ℝ)+1)^(1+ε) := by
  obtain ⟨h,stop⟩ := bounded_deletions nd (3*Radius Q)
  obtain ⟨D,d,vol⟩ := recursive_sizes nd (Radius Q) pos
  let B := ∑ j ∈ range (h+1), c j
  refine ⟨B*(D+1),by positivity,?_⟩
  intro n E mem s
  let H := FreshRun E (3*Radius Q) univ
  let W := orderedVolume s (Radius Q) n H
  have z : orderedDepth s H ≤ h := depth_limit s H (fun j v => by
    simpa using (stop _ E mem s j v).le)
  have r : c (orderedDepth s H) ≤ B := single_le_sum (f := c)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le z))
  have a := (vol _ E mem s).2 W (ordered_size (ordered_volume s H n (by simp))) 0
  rw [Fintype.card_fin,Nat.cast_zero,zero_add] at a
  have k : arrayWork (g n E s) n ≤ B*(W 0+1) :=
    (t n E s).2.2.trans (Nat.mul_le_mul_right _ r)
  have b : (arrayWork (g n E s) n:ℝ) ≤ B*((W 0:ℝ)+1) := by exact_mod_cast k
  apply b.trans
  rw [mul_assoc,add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add a
    (Real.one_le_rpow (by simp) (by positivity))) (Nat.cast_nonneg _)

end
end SparseFO
