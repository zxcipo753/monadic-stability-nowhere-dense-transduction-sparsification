module
public import SparseFO.AddressBuilder
public import SparseFO.Synthesis
public import SparseFO.RankMeter

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {n l Q k : ℕ} {P : Type} {E : Fin n → Fin n → Prop}

def addressRun (p : GraphQuestion P k) (s : Simple E) :
    MarkInput n P → (Fin k → Fin n) → Bool :=
  if t : 0 < n then
    let g := emitQuestion p
    let H := FreshRun E (3*Radius g.1) univ
    let run := compileRows s ⟨0,t⟩ (g.2 (rankDepth s H)) H
    fun a =>
      let v := run a
      fun b => v (if e : 0 < k then b ⟨0,e⟩ else ⟨0,t⟩)
  else let b := emptyQuestion p
       fun _ _ => b

theorem address_run (p : GraphQuestion P k) (s : Simple E) :
    addressRun p s = readAll p (fromRecipes (emitQuestion p).2 n E s) := by
  funext a
  simp only [addressRun,readAll,fromRecipes]
  split
  · simp only [compile_rows]
  rfl

theorem address_correct (p : GraphQuestion P k) (small : k ≤ 1)
    (s : Simple E) (a : MarkInput n P) (b : Fin k → Fin n) :
    addressRun p s a b = true ↔ Sat (assignment E a) p b := by
  obtain ⟨_,_,t⟩ := synthesized_answers p small
  rw [address_run]
  exact (t n E s).2 a b

/-- Charge even inactive alternatives, materialize the truth tables and
count the distance bound in unary. This size depends on the question
and the observed depth alone. -/
def recipeSize {Q : ℕ} : {l : ℕ} → {P : Type} → ScanRecipe Q l P → ℕ
  | _,_,.read _ => 1
  | _,_,@ScanRecipe.combine _ _ _ I _ _ src _ =>
    1+Fintype.card I+Fintype.card (I → Bool)+∑ i, recipeSize (src i)
  | _,_,.any r => 1+recipeSize r
  | _,_,.around d r => 1+d+recipeSize r
  | l,_,@ScanRecipe.split _ _ _ J _ _ src sub =>
    let k := dropSlots Q l
    1+k+Fintype.card (Frozen J k Q)+Fintype.card (ReplyBits J k Q)+
      (∑ j, recipeSize (src j)) + ∑ z, ∑ r, recipeSize (sub z r)

def compilerScale (p : GraphQuestion P k) (fee : ℕ → ℕ) (d : ℕ) :=
  let g := emitQuestion p
  (20+fee d+recipeSize (g.2 d)+(d+1)*(3*Radius g.1+2))^6

def graphDepth (Q : ℕ) (s : Simple E) := rankDepth s (FreshRun E (3*Radius Q) univ)

theorem bounded_startup {K : ∀ X : Type, (X → X → Prop) → Prop}
    (nd : NowhereDense K) (Q : ℕ) (cost : ℕ → ℕ) :
    ∃ B : ℕ, ∀ n (E : Fin n → Fin n → Prop), K _ E → ∀ s : Simple E,
      cost (graphDepth Q s) ≤ B := by
  obtain ⟨h,stop⟩ := bounded_deletions nd (3*Radius Q)
  refine ⟨∑ d ∈ range (h+1), cost d,?_⟩
  intro n E mem s
  have z : graphDepth Q s ≤ h := rank_limit s _ (fun j v => by
    simpa using (stop _ E mem s j v).le)
  exact single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le z))

end
end SparseFO
