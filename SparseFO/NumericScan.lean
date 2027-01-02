module
public import SparseFO.ArrayDispatch

@[expose] public section
open Function Finset
namespace SparseFO
variable {n l k Q b : ℕ} {P I : Type} {E : Fin n → Fin n → Prop} {S : Finset (Fin n)}
    {g : BitStore}

/-- A finite recipe and all the constants for its dispatch tables
depend only on the formula and the observed depth. -/
def countRecipe {Q : ℕ} : {l : ℕ} → {P : Type} → ScanRecipe Q l P → ℕ
  | _,_,.read _ => 1
  | _,_,@ScanRecipe.combine _ _ _ I _ _ src _ =>
    1+Fintype.card I+Fintype.card (I → Bool)+∑ i, countRecipe (src i)
  | _,_,.any r => 1+countRecipe r
  | _,_,.around d r => 1+d+countRecipe r
  | l,_,@ScanRecipe.split _ _ _ J _ _ src sub =>
    let k := dropSlots Q l
    let _ : DecidableEq (Frozen J k Q) := sameFrozen
    1+k+Fintype.card (Frozen J k Q)+Fintype.card (ReplyBits J k Q)+
      (∑ j, countRecipe (src j)) + ∑ z, ∑ r, countRecipe (sub z r)

open scoped Classical in
theorem count_recipe (r : ScanRecipe Q l P) : countRecipe r = recipeSize r := by
  induction r with
  | read => rfl
  | combine _ _ h | any _ h | around _ _ h => simp only [countRecipe,recipeSize,h]
  | @split l P J fi de src sub h t =>
    simp only [countRecipe,recipeSize,h,t]
    apply congrArg₂ (· + ·)
    · congr 4; exact Subsingleton.elim _ _
    apply Finset.sum_congr rfl
    intro z _
    congr 2; exact Subsingleton.elim _ _

def emptyBinder : BinderOrder Empty :=
  ⟨Empty.elim,fun x => False.elim (by have := x.isLt; simp at this),fun i => i.elim,
    fun x => False.elim (by have := x.isLt; simp at this)⟩

def rawBall (n : ℕ) (g d : BitStore) (b : ℕ) :=
  if readLive n d then ((siteCode b).eval n g d).bit else fun _ _ _ => false

theorem raw_ball (S : Finset (Fin n)) (b : ℕ) :
    rawBall n g (maskWord S) b = siteBall g S b := by
  simp only [rawBall,read_live,siteBall]

def numericScan (g : BitStore) (b : ℕ) (x₀ : Fin n) :
    {l : ℕ} → {P I : Type} → (r : ScanRecipe Q l P) → BinderFiles r → TrailStack n l →
      BitStore → PinMap n P I → Assembly n I
  | _,_,_,.read j,_,_,d,f => putSlots x₀ (readSet n d) (fun x => .wire (f j x))
  | _,_,_,@ScanRecipe.combine _ _ _ _ _ _ src tab,c,F,d,f =>
    numberedCombine c.1 x₀ (readSet n d) (fun j => numericScan g b x₀ (src j) (c.2 j) F d f) tab
  | _,_,_,.any src,c,F,d,f =>
    numberedLookup x₀ (readSet n d) (numericScan g b x₀ src c F d f) (fun _ _ => true)
  | _,_,_,.around z src,c,F,d,f =>
    numberedLookup x₀ (readSet n d) (numericScan g b x₀ src c F d f) (rawBall n g d b z)
  | _,_,_,@ScanRecipe.split _ _ _ _ _ _ src sub,c,F,d,f =>
    if readLive n d then
      let B := traceBlocks n g d (Radius Q)
      arrayDispatch x₀ g d F Q b B.toArray B.length c.1 c.2.1
        (fun j => numericScan g b x₀ (src j) (c.2.2.1 j) F d f)
        (fun t w z r a => numericScan g b x₀ (sub z r) (c.2.2.2 z r) t w a)
    else numberedCombine emptyBinder x₀ (readSet n d) Empty.elim (fun _ => false)

end SparseFO
