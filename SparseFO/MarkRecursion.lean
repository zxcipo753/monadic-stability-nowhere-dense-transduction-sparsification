module
public import SparseFO.MarkVolume

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Q l h n i : ℕ} {P J : Type} {f : J → Ink P} {F : GTest P}
    {E : Fin n → Fin n → Prop} {s : Simple E} {S : Finset (Fin n)}

theorem no_more_centers (H : PrefixRun E (3*Radius Q) l S) (s : Simple E)
    (stop : ∀ j, DeletionRun E (3*Radius Q) j → j ≤ l) : S = ∅ := by
  by_contra bad
  obtain ⟨A⟩ := layout_exists E (Radius Q) S
  obtain ⟨x,m⟩ := nonempty_iff_ne_empty.mpr bad
  obtain ⟨j,_⟩ := layout_covers A ⟨x,m⟩
  obtain ⟨p⟩ := paths_exist H A j
  exact (Nat.not_succ_le_self l) (stop _ (AdvanceHistory s p (piece_sub A j)).past)

theorem resolve_end (Q l : ℕ) : ResolveLocal Q l 0 := by
  intro P i F _ _
  refine ⟨1,fun b => ?_⟩
  have e := depth_zero b.simple b.path b.depth
  obtain ⟨p,fit,t⟩ := empty_scan (n := b.n) Q P
  refine ⟨p,⟨by rw [e]; exact fit,?_⟩,by rw [e,card_empty,one_mul]; exact t.trans (by omega)⟩
  intro _ _ _ x g
  have m := g rfl; rw [e] at m; exact (notMem_empty _ m).elim

theorem fork_run [Fintype J] (loc : LocalAt Q {i} F)
    (H : PrefixRun E (3*Radius Q) l S) (m : S.Nonempty)
    (L : Layout E (Radius Q) S) (p : ∀ j, PathChoice H (ClusterPiece L j))
    (order : L = computedLayout E S (Radius Q)) (pick : p = chosenPaths H L)
    (V : BlockId L → ℕ → ℕ)
    (t : ∀ j, OrderedTree s (Radius Q) (AdvanceHistory s (p j) (piece_sub L j)) (V j))
    (depth : orderedDepth s H ≤ h+1)
    (A : QueryBank f F Q (dropSlots Q l) i) {c : ℕ} {d : J → ℕ}
    (old : ∀ j, ScanBound Q l (h+1) true (f j) (d j))
    (ch : ∀ b : MarkBoard Q (l+1) h, ∃ g : ChildPrograms b.n Q (dropSlots Q l) J,
      BankRun A b g ∧ bankWork g b.S.card ≤ c*(b.W 0+1)) :
    let b : MarkBoard Q l (h+1) :=
      ⟨n,E,s,S,H,depth,LevelVolume L V,.fork H m L p order pick V t⟩
    ∃ g : MarkProgram n Q P, DeliversMark b g true (fun G x => Full F G (fun _ => x)) ∧
      arrayWork g S.card ≤ forkRate J (dropSlots Q l) Q d c * (LevelVolume L V 0+1) := by
  intro b
  let B : BlockId L → MarkBoard Q (l+1) h := fun j =>
    ⟨n,E,s,NextSet (p j),AdvanceHistory s (p j) (piece_sub L j),
      depth_down s H depth m L p order pick j,V j,t j⟩
  choose src read price using fun j => old j b
  choose sub run small using fun j => ch (B j)
  obtain ⟨route,cover⟩ := routed_cover m L
  let names := fun j => Classical.choice (name_deletions (p j))
  let D := fun j => blockData E (names j)
  let which := fun x => pickGone (names (route x)) x
  refine ⟨.split D route which src sub,?_,split_work L V D (fun _ => rfl)
    route which src sub price small⟩
  constructor
  · refine FitsRows.split (fun r => (read r).1) ?_ (fun j z => piece_sub L j ((names j).mem z))
      ?_ (fun j z r => (run j z r).1)
    · exact fun j y hy => piece_sub L j (((names j).residual y).mp hy).1
    intro x mx
    exact (picked_gone (names (route x)) (cover x mx x
      (within_longer (r := 0) ⟨mx,rfl⟩ (Nat.zero_le _)))).1
  intro a U eq x mem
  let j := route x
  obtain ⟨mx,answer⟩ := local_return s U loc (piece_sub L j) (mem rfl) (cover x (mem rfl))
  have good (r) (y : Fin n) (v : y ∈ S) :
      runMarks (src r) a y = true ↔ f r (layer s S U) y := (read r).2 a U eq y (fun _ => v)
  rw [runMarks]
  exact (mark_return A (B j) (names j) (fun r => runMarks (src r) a) U
    (run j) (piece_sub L j) good x mx).trans answer

theorem resolve_step (child : ResolveLocal Q (l+1) h) : ResolveLocal Q l (h+1) := by
  intro P i F b loc
  obtain ⟨J,fin,f,old,test⟩ := finite_columns b
  let _ := Fintype.ofFinite J
  obtain ⟨A⟩ := query_bank test (dropSlots Q l)
  obtain ⟨c,ch⟩ := bank_run A child
  change ∀ j, ∃ d, ScanBound Q l (h+1) true (f j) d at old
  choose d bound using old
  let rate := forkRate J (dropSlots Q l) Q d c
  refine ⟨rate+1,?_⟩
  rintro ⟨n,E,s,S,H,depth,W,t⟩
  cases t with
  | empty =>
    obtain ⟨p,fit,e⟩ := empty_scan (n := n) Q P
    refine ⟨p,⟨fit,fun _ _ _ x a => (notMem_empty x (a rfl)).elim⟩,?_⟩
    exact e.trans (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  | fork H m L p order pick V t =>
    obtain ⟨g,ok,e⟩ := fork_run loc H m L p order pick V t depth A bound ch
    exact ⟨g,ok,e.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩

theorem resolve_all (Q l h : ℕ) : ResolveLocal Q l h := by
  induction h generalizing l with
  | zero => exact resolve_end Q l
  | succ h ih => exact resolve_step (ih (l+1))

end
end SparseFO
