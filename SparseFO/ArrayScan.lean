module
public import SparseFO.ArrayBlocks

@[expose] public section
open Function Finset
namespace SparseFO
open scoped Classical
noncomputable section
variable {n k m l Q : ℕ} {P I J : Type} {E : Fin n → Fin n → Prop} {g : BitStore}
    {S C T : Finset (Fin n)}

/-- Generate the installed instructions directly from a recipe,
using stored path bits both in ROMs and on the frozen input pins. -/
def arrayScan (g : BitStore) (s : Simple E) (b : ℕ) (x₀ : Fin n) :
    {l : ℕ} → {P I : Type} → ScanRecipe Q l P → {S : Finset (Fin n)} →
    PrefixRun E (3*Radius Q) l S → PinMap n P I → Assembly n I
  | _,_,_,.read j,S,_,f => putSlots x₀ S (fun x => .wire (f j x))
  | _,_,_,@ScanRecipe.combine _ _ _ _ _ _ src tab,S,H,f =>
    combinePanel x₀ S (fun j => arrayScan g s b x₀ (src j) H f) tab
  | _,_,_,.any src,S,H,f =>
    lookupPanel x₀ S S (arrayScan g s b x₀ src H f) (fun _ _ => true)
  | _,_,_,.around d src,S,H,f =>
    lookupPanel x₀ S S (arrayScan g s b x₀ src H f) (siteBall g S b d)
  | _,P,_,@ScanRecipe.split _ _ _ _ _ _ src sub,S,H,f =>
    if m : S.Nonempty then
      let L := rankLayout E S (Radius Q)
      let p := rankPaths H L
      let names := fun i => sortedNames (p i)
      let route := blockOwner L m
      forkPanel x₀ S (portVector fun i => siteBlock g b (names i)) route
        (fun x => firstGone (names (route x)) x)
        (fun j => arrayScan g s b x₀ (src j) H f)
        (fun i z r a => arrayScan g s b x₀ (sub z r)
          (AdvanceHistory s (p i) (piece_sub L i)) a)
    else lowerRows x₀ (vacant n Q P) S f

theorem array_scan (e : ShowsGraph g E) (s : Simple E) {b : ℕ} (u : Span Q ≤ b)
    (x₀ : Fin n) (r : ScanRecipe Q l P) (H : PrefixRun E (3*Radius Q) l S)
    (f : PinMap n P I) (cap : recipeSize r ≤ b) :
    arrayScan g s b x₀ r H f = lowerRows x₀ (buildScan s r H) S f := by
  induction r generalizing I S with
  | read => rw [arrayScan,buildScan,lowerRows]
  | combine src tab ih =>
    rw [recipeSize] at cap
    rw [arrayScan,buildScan,lowerRows]
    apply congrArg (fun a => combinePanel x₀ _ a tab)
    funext j
    exact ih j _ _ ((single_le_sum (f := fun i => recipeSize (src i))
      (fun _ _ => Nat.zero_le _) (mem_univ j)).trans (by omega))
  | any src ih =>
    rw [recipeSize] at cap
    rw [arrayScan,buildScan,lowerRows,ih _ _ (by omega)]
  | around d src ih =>
    rw [recipeSize] at cap
    rw [arrayScan,buildScan,lowerRows,ih _ _ (by omega),site_ball e S (by omega : d ≤ b)]
  | split src sub ih tail =>
    rw [arrayScan,buildScan]
    split
    next m =>
      rw [recipeSize] at cap
      dsimp only at cap ⊢
      have c (j) : recipeSize (src j) ≤ b := (single_le_sum (f := fun i => recipeSize (src i))
        (fun _ _ => Nat.zero_le _) (mem_univ j)).trans (by omega)
      have d (z r) : recipeSize (sub z r) ≤ b := by
        apply (single_le_sum (f := fun i => recipeSize (sub z i))
          (fun _ _ => Nat.zero_le _) (mem_univ r)).trans
        apply (single_le_sum (f := fun j => ∑ i, recipeSize (sub j i))
          (fun _ _ => Nat.zero_le _) (mem_univ z)).trans
        omega
      simp only [lowerRows,port_vector,site_fork e u,fun j => ih j H f (c j)]
      congr 1
      funext i z r a
      exact tail z r _ _ (d z r)
    rfl

end
end SparseFO
