module
public import SparseFO.RecipeLocalization
public import SparseFO.RecipeReturn

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {P J : Type} {f : J → Ink P} {F : GTest P} {Q k i l h : ℕ}

abbrev ReplyRecipes (Q l k : ℕ) (J : Type) :=
  Option (Fin k) → ReplyBits J k Q → ScanRecipe Q l (Frozen J k Q)

def buildBank (b : RankBoard Q l h) (p : ReplyRecipes Q l k J) : ChildPrograms b.n Q k J :=
  fun z r => buildOn (p z r) b

def BankMakes [Fintype J] (A : QueryBank f F Q k i) (p : ReplyRecipes Q l k J) (c h : ℕ) :=
  ∀ b : RankBoard Q l h, RankBank A b (buildBank b p) ∧
    bankWork (buildBank b p) b.S.card ≤ c*(b.W 0+1)

theorem plan_bank [Fintype J] (A : QueryBank f F Q k i) (s : PlanLocal Q l h) :
    ∃ (p : ReplyRecipes Q l k J) (c : ℕ), BankMakes A p c h := by
  have t := fun z r => plan_formula s (A.ok z r)
  unfold Plannable at t
  choose p c u using t
  refine ⟨p,∑ z, ∑ r, c z r,fun b => ⟨fun z r => (u z r b).1,?_⟩⟩
  rw [bankWork,sum_mul]
  apply sum_le_sum; intro z _
  rw [sum_mul]
  exact sum_le_sum fun r _ => (u z r b).2

theorem plan_end (Q l : ℕ) : PlanLocal Q l 0 := by
  intro P i F _ _
  refine ⟨.combine (I := Empty) Empty.elim (fun _ => false),1,fun b => ?_⟩
  have e := rank_zero b.simple b.path b.depth
  rw [buildOn,buildScan]
  refine ⟨⟨.combine _ (fun j => j.elim),?_⟩,by simp [arrayWork,card_eq_zero.mpr e]⟩
  intro _ _ _ x g
  have m := g rfl; rw [e] at m; exact (notMem_empty _ m).elim

end
end SparseFO
