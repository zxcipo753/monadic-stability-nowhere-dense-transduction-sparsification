module
public import SparseFO.RecipeBank

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {Q l h n i : ℕ} {P J : Type} {f : J → Ink P} {F : GTest P}
    {E : Fin n → Fin n → Prop} {s : Simple E} {S : Finset (Fin n)}

theorem plan_fork [Fintype J] [DecidableEq J] (loc : LocalAt Q {i} F)
    (H : PrefixRun E (3*Radius Q) l S) (m : S.Nonempty)
    (L : Layout E (Radius Q) S) (p : ∀ j, PathChoice H (ClusterPiece L j))
    (order : L = rankLayout E S (Radius Q)) (pick : p = rankPaths H L)
    (V : BlockId L → ℕ → ℕ)
    (t : ∀ j, RankedTree s (Radius Q) (AdvanceHistory s (p j) (piece_sub L j)) (V j))
    (depth : rankDepth s H ≤ h+1)
    (A : QueryBank f F Q (dropSlots Q l) i) {c : ℕ} {d : J → ℕ}
    {a : J → ScanRecipe Q l P} {r : ReplyRecipes Q (l+1) (dropSlots Q l) J}
    (old : ∀ j, MakesColumn true (f j) (a j) (d j) (h+1)) (ch : BankMakes A r c h) :
    let b : RankBoard Q l (h+1) :=
      ⟨n,E,s,S,H,depth,LevelVolume L V,.fork H m L p order pick V t⟩
    let g := buildOn (.split a r) b
    RankOutput b g true (fun G x => Full F G (fun _ => x)) ∧
      arrayWork g S.card ≤ forkRate J (dropSlots Q l) Q d c * (LevelVolume L V 0+1) := by
  intro b g
  let B : BlockId L → RankBoard Q (l+1) h := fun j =>
    ⟨n,E,s,NextSet (p j),AdvanceHistory s (p j) (piece_sub L j),
      rank_down s H depth m L p order pick j,V j,t j⟩
  let src := fun j => buildOn (a j) b
  let sub := fun j => buildBank (B j) r
  have read := fun j => (old j b).1
  have run := fun j => (ch (B j)).1
  let route := blockOwner L m
  have cover := owner_covers L m
  let names := fun j => sortedNames (p j)
  let D := fun j => blockData E (names j)
  let which := fun x => firstGone (names (route x)) x
  have built : g = MarkProgram.split D route which src sub := by
    subst p L
    dsimp only [g,buildOn,b]
    rw [buildScan,dite_eq_left m]
    simp only [rank_block]
    rfl
  rw [built]
  refine ⟨?_,split_work L V D (fun _ => rfl)
    route which src sub (fun j => (old j b).2) (fun j => (ch (B j)).2)⟩
  constructor
  · refine FitsRows.split (fun j => (read j).1) ?_ (fun j z => piece_sub L j ((names j).mem z))
      ?_ (fun j z u => (run j z u).1)
    · exact fun j y hy => piece_sub L j (((names j).residual y).mp hy).1
    intro x mx
    exact (first_gone (names (route x)) (cover x mx x
      (within_longer (r := 0) ⟨mx,rfl⟩ (Nat.zero_le _)))).1
  intro bits U eq x mem
  let j := route x
  obtain ⟨mx,answer⟩ := local_return s U loc (piece_sub L j) (mem rfl) (cover x (mem rfl))
  have good (z) (y : Fin n) (v : y ∈ S) :
      runMarks (src z) bits y = true ↔ f z (layer s S U) y := (read z).2 bits U eq y (fun _ => v)
  rw [runMarks]
  exact (sorted_return A (B j) (names j) (fun z => runMarks (src z) bits) U
    (run j) (piece_sub L j) good x mx).trans answer

end
end SparseFO
