module
public import SparseFO.SyntaxOrders

@[expose] public section
open Function Finset
namespace SparseFO


variable {Q l k : ℕ} {P : Type}

abbrev SizedRecipe (Q l : ℕ) (P : Type) := ScanRecipe Q l P × SmallBox ℕ

def countedRecipe (r : ScanRecipe Q l P) : SizedRecipe Q l P := (r,.up (countRecipe r))

/-- Tabulate the Boolean functions while accumulating the sizes of the
subtrees. The second component is used for choosing the path tables. -/
def recipeJob : {l : ℕ} → {P : Type} → (r : ScanRecipe Q l P) → FormJob (countedRecipe r)
  | _,_,.read _ => .record _
  | _,_,@ScanRecipe.combine _ _ _ I _ _ src tab =>
    let bank := FormJob.table (v := fun i => countedRecipe (src i)) fun i => recipeJob (src i)
    bank.pair (formTruth tab) fun row t =>
      ((.combine (fun i => (row i).1) (fun a => (t a).down) : ScanRecipe Q _ _),
        ULift.up.{1,0} (1+Fintype.card I+Fintype.card (I → Bool)+∑ i, (row i).2.down))
  | _,_,.any r =>
    (recipeJob r).map fun a => (ScanRecipe.any a.1,ULift.up.{1,0} (1+a.2.down))
  | _,_,.around d r =>
    (recipeJob r).map fun a => (ScanRecipe.around d a.1,ULift.up.{1,0} (1+d+a.2.down))
  | l,_,@ScanRecipe.split _ _ _ J _ _ src sub =>
    let k := dropSlots Q l
    let _ : DecidableEq (Frozen J k Q) := sameFrozen
    let bank := FormJob.table (v := fun j => countedRecipe (src j)) fun j => recipeJob (src j)
    let todo := FormJob.table (v := fun z a => countedRecipe (sub z a))
      fun z => FormJob.table (fun a => recipeJob (sub z a))
    bank.pair todo fun row t =>
      (ScanRecipe.split (Q := Q) (l := l) (fun j => (row j).1) (fun z a => (t z a).1),
        ULift.up.{1,0} (1+k+Fintype.card (Frozen J k Q)+Fintype.card (ReplyBits J k Q)+
          (∑ j, (row j).2.down) + ∑ z, ∑ a, (t z a).2.down))

def specializeJob (p : GraphQuestion P k) (d : ℕ) :
    FormJob (countedRecipe ((emitQuestion p).2 d)) :=
  .call countedRecipe (questionJob p d) recipeJob

theorem specialize_job (p : GraphQuestion P k) (d : ℕ) :
    (specializeJob p d).exec.val = countedRecipe ((emitQuestion p).2 d) ∧
    (specializeJob p d).steps =
      1+(questionJob p d).steps+(recipeJob ((emitQuestion p).2 d)).steps := by
  refine ⟨form_value _,?_⟩
  rw [specializeJob,FormJob.steps,form_value]

end SparseFO
