module
public import SparseFO.LateBranches
public import SparseFO.ShortCycles

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

open Filter
variable {L : ℕ → Type} {K : Structures L} {f g : Bare L TwoRoles} {k l : ℕ}

theorem no_late_branches {W : TrialStage → Type} [∀ s, Nonempty (W s)]
    (D : ∀ s, StructureOn L (W s)) (low : MatrixLow K 1 1) (mem : ∀ s, K _ (D s))
    (small : ∀ s, ¬ RectangleOf (AtPair (D s) f) k) (other : ∀ s, ¬ RectangleOf (AtPair (D s) g) l)
    (r : ℕ) (bad : ∀ s, CliqueMinor (PairedEdges (D s) f g) r s.2) : False := by
  unfold CliqueMinor at bad
  choose S a cen dis walk touch using bad
  obtain ⟨U,law⟩ := index_limit Unit Blocks
  let _ : ∀ w : TrialPlace, Nonempty (FamilyAt W w) := fun w => inferInstanceAs (Nonempty (W w.stage))
  let V : ∀ w : TrialPlace, StructureOn L (FamilyAt W w) := fun w => D w.stage
  let z (c : Bool) (w : TrialPlace) := a w.stage (LateIndex w c)
  let C : RowTable W Unit := fun s i => Point (a s i)
  have el := past_elementary D U
  have fs : FinSatOver (HistoryModel D U) (Past W U)
      (Point (LiftPoint U (X := FamilyAt W) (z false)))
      (Point (LiftPoint U (X := FamilyAt W) (z true))) := fs_of_product (late_independent law D C C)
  obtain ⟨B,A,h,first,last,cover⟩ :=
    dependent_sides el (omit_limit U V low (fun w => mem w.stage)) fs
  have same : StaysTogether (HistoryModel D U) f g B :=
    fun _ _ => edge_same_side el h cover
      (rectangle_limit (E := V) (u := U) (d := f) (s := k) (Eventually.of_forall fun w => small w.stage))
      (rectangle_limit (E := V) (u := U) (d := g) (s := l) (Eventually.of_forall fun w => other w.stage))
  have diff : Mean U (fun w => LateIndex w false ≠ LateIndex w true) :=
    Eventually.mono (ordered_indices law
      (show Late 0 < Late 1 from Sum.Lex.inr_lt_inr_iff.mpr (Nat.zero_lt_succ _))) fun _ e => e.ne
  have contacts := Eventually.mono diff fun w e => touch w.stage _ _ e
  obtain ⟨x,hx⟩ := mean_choose (X := FamilyAt W) contacts
  obtain ⟨y,hy⟩ := mean_choose (X := FamilyAt W) hx
  have i : Mean U (fun w => LateBranch S false w (x w)) := Eventually.mono hy fun _ t => t.1
  have j : Mean U (fun w => LateBranch S true w (y w)) := Eventually.mono hy fun _ t => t.2.1
  have p := branch_side law dis same false (x := z false) (y := x) (r := r)
    (Eventually.mono i fun w t => walk w.stage _ _ t)
  have q := branch_side law dis same true (x := z true) (y := y) (r := r)
    (Eventually.mono j fun w t => walk w.stage _ _ t)
  have eq := same _ _ (outside_past law dis i) (outside_past law dis j)
    (branch_edge (Eventually.mono hy fun _ t => t.2.2))
  have out := outside_past law dis (c := true) (x := z true)
    (Eventually.of_forall fun w => cen w.stage _)
  rw [← common_base el h] at out
  exact out ⟨q.mpr (eq.mp (p.mp first)),last⟩

/-- Two definable relations with separate rectangle exclusions may be
symmetrized and united without losing the shallow minor exclusions. -/
theorem weak_union (low : MatrixLow K 1 1)
    (small : ∀ X D, K X D → ¬ RectangleOf (AtPair D f) k)
    (other : ∀ X D, K X D → ¬ RectangleOf (AtPair D g) l) (r : ℕ) :
    ∃ n, ∀ X D, K X D → ¬ CliqueMinor (PairedEdges D f g) r n := by
  by_contra! bad
  choose X D m h using bad
  let W := fun s : TrialStage => X (s.2+1)
  let V : ∀ s, StructureOn L (W s) := fun s => D (s.2+1)
  have non (s : TrialStage) : Nonempty (W s) := by
    obtain ⟨_,c,_⟩ := h (s.2+1)
    exact ⟨c 0⟩
  exact no_late_branches V low (fun s => m _) (fun s => small _ _ (m _))
    (fun s => other _ _ (m _)) r (fun s => minor_smaller (Nat.le_succ _) (h (s.2+1)))

end
end SparseFO
