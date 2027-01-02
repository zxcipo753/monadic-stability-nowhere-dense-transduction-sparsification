module
public import SparseFO.RecipeFork
public import SparseFO.UniformScans

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {Q l h i : ℕ} {P : Type} {F : GTest P} {u : Bool}

theorem plan_step (child : PlanLocal Q (l+1) h) : PlanLocal Q l (h+1) := by
  intro P i F b loc
  obtain ⟨J,fin,f,old,test⟩ := finite_columns b
  let _ := Fintype.ofFinite J
  obtain ⟨A⟩ := query_bank test (dropSlots Q l)
  obtain ⟨r,c,ch⟩ := plan_bank A child
  unfold Plannable at old
  choose src d bound using old
  let rate := forkRate J (dropSlots Q l) Q d c
  refine ⟨.split src r,rate+1,?_⟩
  rintro ⟨n,E,s,S,H,depth,W,t⟩
  cases t with
  | empty =>
    obtain ⟨fit,e⟩ := vacant_rows n Q P
    dsimp only [buildOn]
    rw [buildScan,dite_eq_right Finset.not_nonempty_empty]
    exact ⟨⟨fit,fun _ _ _ x m => (notMem_empty x (m rfl)).elim⟩,
      by rw [card_empty]; exact e.trans (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))⟩
  | fork H m L p order pick V t =>
    obtain ⟨ok,e⟩ := plan_fork loc H m L p order pick V t depth A bound ch
    exact ⟨ok,e.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩

theorem plan_all (Q l h : ℕ) : PlanLocal Q l h := by
  induction h generalizing l with
  | zero => exact plan_end Q l
  | succ h ih => exact plan_step (ih (l+1))

abbrev Recipes (Q : ℕ) (P : Type) := ℕ → ScanRecipe Q 0 P

def fromRecipes (p : Recipes Q P) : Installed P Q :=
  fun _ E s => let H := FreshRun E (3*Radius Q) univ
               buildScan s (p (rankDepth s H)) H

/-- The only input to the choice of a finite instruction tree is the
integer depth. No graph or marked array is available at this point. -/
theorem recipe_scans (test : Budget (InputInk P) Q (AtSlot u i) F) :
    ∃ (p : Recipes Q P) (c : ℕ → ℕ), RankTracks F u (fromRecipes p) c := by
  have each := fun d => plan_formula (plan_all Q 0 d) test
  unfold Plannable at each
  choose p c h using each
  refine ⟨p,c,?_⟩
  intro n E s H d W
  obtain ⟨fit,price⟩ := h d (rankBoard s Q)
  refine ⟨fit.1,fun a => fit.2 a (fun j y => a j y = true) (fun _ _ _ => Iff.rfl),?_⟩
  change arrayWork (fromRecipes p n E s) (univ : Finset (Fin n)).card ≤ c d*(W 0+1) at price
  rwa [card_univ,Fintype.card_fin] at price

end
end SparseFO
