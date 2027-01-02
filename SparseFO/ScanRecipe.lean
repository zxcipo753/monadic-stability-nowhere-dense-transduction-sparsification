module
public import SparseFO.OrderedRouting
public import SparseFO.RankedRows

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
/-- A recipe contains no vertex numbers, graph predicates, live sets,
routes, or functions of the input graph. At each split the very same
children are instantiated on every block. -/
inductive ScanRecipe (Q : ℕ) : ℕ → Type → Type 1 where
  | read {l P} (j : P) : ScanRecipe Q l P
  | combine {l P I} [Fintype I] [DecidableEq I] (src : I → ScanRecipe Q l P)
      (tab : (I → Bool) → Bool) : ScanRecipe Q l P
  | any {l P} (src : ScanRecipe Q l P) : ScanRecipe Q l P
  | around {l P} (d : ℕ) (src : ScanRecipe Q l P) : ScanRecipe Q l P
  | split {l P J} [Fintype J] [DecidableEq J] (src : J → ScanRecipe Q l P)
      (sub : Option (Fin (dropSlots Q l)) → ReplyBits J (dropSlots Q l) Q →
        ScanRecipe Q (l+1) (Frozen J (dropSlots Q l) Q)) : ScanRecipe Q l P

variable {n l Q h : ℕ} {P : Type} {E : Fin n → Fin n → Prop} {S : Finset (Fin n)}

def vacant (n Q : ℕ) (P : Type) : MarkProgram n Q P :=
  .combine (I := Empty) Empty.elim (fun _ => false)

def buildScan (s : Simple E) : {l : ℕ} → {P : Type} → ScanRecipe Q l P →
    {S : Finset (Fin n)} → PrefixRun E (3*Radius Q) l S → MarkProgram n Q P
  | _,_,.read j,_,_ => .read j
  | _,_,@ScanRecipe.combine _ _ _ _ _ _ src tab,_,H => .combine (fun i => buildScan s (src i) H) tab
  | _,_,.any src,S,H => .any S (buildScan s src H)
  | _,_,.around d src,S,H =>
    .around S (rankBall E S d) (buildScan s src H)
  | _,P,@ScanRecipe.split _ _ _ _ _ _ src sub,S,H =>
    if m : S.Nonempty then
      let L := rankLayout E S (Radius Q)
      let p := rankPaths H L
      let names := fun j => sortedNames (p j)
      let route := blockOwner L m
      .split (fun j => rankBlock E (names j)) route
        (fun x => firstGone (names (route x)) x)
        (fun j => buildScan s (src j) H)
        (fun j z r => buildScan s (sub z r) (AdvanceHistory s (p j) (piece_sub L j)))
    else vacant n Q P

def buildOn (p : ScanRecipe Q l P) (b : RankBoard Q l h) := buildScan b.simple p b.path

def MakesColumn (u : Bool) (F : Ink P) (p : ScanRecipe Q l P) (c h : ℕ) :=
  ∀ b : RankBoard Q l h, RankOutput b (buildOn p b) u F ∧
    arrayWork (buildOn p b) b.S.card ≤ c*(b.W 0+1)

def Plannable (Q l h : ℕ) (u : Bool) (F : Ink P) :=
  ∃ (p : ScanRecipe Q l P) (c : ℕ), MakesColumn u F p c h

theorem vacant_rows (n Q : ℕ) (P : Type) :
    FitsRows (vacant n Q P) ∅ true ∧ arrayWork (vacant n Q P) 0 ≤ 1 :=
  ⟨.combine _ (fun i => i.elim),by simp [vacant,arrayWork]⟩

end
end SparseFO
