module
public import SparseFO.DependentSides

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

open Filter
variable {L : ℕ → Type} {W : TrialStage → Type} {U : Ultrafilter TrialPlace}
  {H : ∀ s, StructureOn L (W s)} {f g : Bare L TwoRoles}
  {x y : ∀ w, FamilyAt W w} {r : ℕ}

abbrev Branches (W : TrialStage → Type) := ∀ s : TrialStage, Fin s.2 → W s → Prop

def LateBranch (P : Branches W) (c : Bool) (w : TrialPlace) := P w.stage (LateIndex w c)

theorem outside_past (law : IndexLaw U) {P : Branches W}
    (dis : ∀ s i j x, P s i x → P s j x → i = j) {c : Bool}
    (inside : Mean U (fun w => LateBranch P c w (x w))) :
    LiftPoint U (X := FamilyAt W) x ∉ Past W U := by
  rintro ⟨n,g,e⟩
  let T := fun (s : TrialStage) (v : Fin n → Fin s.2) (i _ : Fin s.2) => P s i (g s v)
  let k := if c then 1 else 0
  have hit : Mean U (fun w => T w.stage (History n w) (w.pos (Late k)) (w.pos (Late (k+1)))) :=
    Eventually.mono (Eventually.and inside ((lift_equal _ _ _).mp e))
      fun w h => by change LateBranch P c w (g w.stage (History n w)); rw [h.2]; exact h.1
  have step : Early n < Early (n+1) := Sum.Lex.inl_lt_inl_iff.mpr (Nat.lt_succ_self _)
  have early := (shift_pair law (n := n) (fun j _ => Sum.Lex.inl_lt_inr j k)
    (show Late k < Late (k+1) from Sum.Lex.inr_lt_inr_iff.mpr (Nat.lt_succ_self _))
    (fun _ lt => Sum.Lex.inl_lt_inl_iff.mpr lt) step T).mp hit
  obtain ⟨w,h,g,lt⟩ := (Eventually.and early (Eventually.and hit
    (ordered_indices law (show Early n < Late k from Sum.Lex.inl_lt_inr _ _)))).exists
  exact lt.ne (dis _ _ _ _ h g)

theorem mean_either {I : Type} (u : Ultrafilter I) (p q : I → Prop)
    (e : Mean u fun i => p i ∨ q i) : Mean u p ∨ Mean u q := by
  by_cases h : Mean u p
  · exact .inl h
  exact .inr (Eventually.mono (Eventually.and e ((mean_neg _ _).mpr h))
    fun _ g => g.1.resolve_left g.2)

variable [∀ s, Nonempty (W s)]

theorem branch_edge (h : Mean U fun w => PairedEdges (H w.stage) f g (x w) (y w)) :
    PairedEdges (HistoryModel H U) f g
      (LiftPoint U (X := FamilyAt W) x) (LiftPoint U (X := FamilyAt W) y) := by
  let _ : ∀ w : TrialPlace, Nonempty (FamilyAt W w) := fun w => inferInstanceAs (Nonempty (W w.stage))
  unfold PairedEdges HistoryModel
  rw [pair_limit,pair_limit,pair_limit,pair_limit]
  exact (mean_either U _ _ h).imp_right (fun a =>
    (mean_either U _ _ a).imp_right (fun b => mean_either U _ _ b))

def StaysTogether (D : StructureOn L (HistAmbient W U)) (f g : Bare L TwoRoles)
    (B : Set (HistAmbient W U)) :=
  ∀ u v, u ∉ Past W U → v ∉ Past W U → PairedEdges D f g u v → (u ∈ B ↔ v ∈ B)

theorem branch_side (law : IndexLaw U) {P : Branches W} {B : Set (HistAmbient W U)}
    (dis : ∀ s i j x, P s i x → P s j x → i = j)
    (same : StaysTogether (HistoryModel H U) f g B) (c : Bool)
    (path : Mean U fun w =>
      Within (PairedEdges (H w.stage) f g) (LateBranch P c w) (x w) r (y w)) :
    LiftPoint U (X := FamilyAt W) x ∈ B ↔ LiftPoint U (X := FamilyAt W) y ∈ B := by
  let _ : ∀ w : TrialPlace, Nonempty (FamilyAt W w) := fun w => inferInstanceAs (Nonempty (W w.stage))
  induction r generalizing y with
  | zero =>
    rw [(lift_equal U x y).mpr (Eventually.mono path fun _ t => t.2)]
  | succ r ih =>
    rcases mean_either U (fun w =>
      Within (PairedEdges (H w.stage) f g) (LateBranch P c w) (x w) r (y w)) _ path with m|m
    · exact ih m
    obtain ⟨z,e⟩ := mean_choose (X := FamilyAt W) (Eventually.mono m fun _ t => t.2)
    have u := Eventually.mono e fun _ t => t.1
    refine (ih u).trans (same _ _ ?_ ?_ (branch_edge (Eventually.mono e fun _ t => t.2)))
    · exact outside_past law dis (c := c) (Eventually.mono u fun _ t => within_end t)
    exact outside_past law dis (c := c) (Eventually.mono m fun _ t => t.1)

end
end SparseFO
