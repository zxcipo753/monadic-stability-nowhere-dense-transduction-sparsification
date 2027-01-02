module
public import SparseFO.NumericScan

@[expose] public section
open Function Finset
namespace SparseFO
open scoped Classical
noncomputable section
variable {n l Q b : ℕ} {P I : Type} {E : Fin n → Fin n → Prop} {S : Finset (Fin n)}
    {g : BitStore}

/-- An intermediate specification used only to relate two physical numberings. -/
def routedProgram (g : BitStore) (s : Simple E) (b : ℕ) :
    {l : ℕ} → {P : Type} → ScanRecipe Q l P → {S : Finset (Fin n)} →
      PrefixRun E (3*Radius Q) l S → MarkProgram n Q P
  | _,_,.read j,_,_ => .read j
  | _,_,@ScanRecipe.combine _ _ _ _ _ _ src tab,_,H =>
    .combine (fun i => routedProgram g s b (src i) H) tab
  | _,_,.any src,S,H => .any S (routedProgram g s b src H)
  | _,_,.around d src,S,H => .around S (siteBall g S b d) (routedProgram g s b src H)
  | _,P,@ScanRecipe.split _ _ _ _ _ _ src sub,S,H =>
    if m : S.Nonempty then
      let L := rankLayout E S (Radius Q)
      let p := rankPaths H L
      let names := fun i => sortedNames (p i)
      let route := blockOwner L m
      .split (fun i => siteBlock g b (names i)) route
        (fun x => firstGone (names (route x)) x)
        (fun i => routedProgram g s b (src i) H)
        (fun i z r => routedProgram g s b (sub z r) (AdvanceHistory s (p i) (piece_sub L i)))
    else vacant n Q P

theorem routed_program (s : Simple E) (x₀ : Fin n) (r : ScanRecipe Q l P)
    (H : PrefixRun E (3*Radius Q) l S) (f : PinMap n P I) :
    lowerRows x₀ (routedProgram g s b r H) S f = arrayScan g s b x₀ r H f := by
  induction r generalizing I S with
  | read => rw [routedProgram,lowerRows,arrayScan]
  | combine src tab ih => simp only [routedProgram,lowerRows,arrayScan,ih]
  | any src ih => rw [routedProgram,lowerRows,arrayScan,ih]
  | around z src ih => rw [routedProgram,lowerRows,arrayScan,ih]
  | split src sub old child =>
    rw [routedProgram,arrayScan]
    split
    · simp only [lowerRows,port_vector,old]
      congr 1
      funext i z r a
      exact child z r _ _
    rfl

theorem lower_invariant {J : Type} (x₀ : Fin n) (r : MarkProgram n Q P) (S : Finset (Fin n))
    (f : PinMap n P I) (t : PinMap n P J) :
    panelMass (lowerRows x₀ r S f) = panelMass (lowerRows x₀ r S t) := by
  induction r generalizing I S with
  | read => rw [lowerRows,lowerRows,put_mass _ _ _ 2 (fun _ => rfl),put_mass _ _ _ 2 (fun _ => rfl)]
  | combine src tab ih => simp only [lowerRows,combine_mass,fun i => ih i S f t]
  | any A src ih => rw [lowerRows,lowerRows,lookup_mass,lookup_mass,ih A f t]
  | around A z src ih => rw [lowerRows,lowerRows,lookup_mass,lookup_mass,ih A f t]
  | split d route which src sub ih tail =>
    simp only [lowerRows,fork_mass,fun j => ih j S f t]

end
end SparseFO
