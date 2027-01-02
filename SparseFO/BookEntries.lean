module
public import SparseFO.SupplyPairs

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J : Type} {n m : ℕ}
    {D : PoolData L X}

variable {s : BuiltPanel D} {A : ∀ o, StructureOn L (X o)}
    {c : PanelCodes s} {P : SortBook L (IndexTag s) (PadWidth c)}

variable {h : BookFit A c P} {i : IndexTag s} (onto : NodesOnto h) (pull : RealPull A D)
include onto pull

theorem supply_pair [Encodable (Σ n, L n)] {m : ℕ} {l r : IndexTag s} {a b q : Bare (PoolLang L) TwoRoles}
    (u : ShelfLevel s l < ShelfLevel s i) (v : ShelfLevel s r < ShelfLevel s i)
    (ty : ∀ o x y, Interp (D o) q (AtTwo x y) → InsideTag (D o) (LabelAt s.1 l).val x ∧
      InsideTag (D o) (LabelAt s.1 r).val y)
    (law : ∀ o, PairImage (D o) a b (LabelAt s.1 i).val q)
    (ban : ∀ o, ¬ RectangleOf (fun x y => Interp (D o) q (AtTwo x y)) m) :
    ∃ e : SortEntry P (ShelfLevel s) i, PrintedEntry e ∧ ∀ o, Interp (A o) (EntryCheck e) Empty.elim := by
  obtain ⟨f,pr,g⟩ := issue_rule h pull i (AtTwo l r) (JoinedPair a b)
  have sup := pair_supply law ty
  have eq : Sum.elim (fun _ : Unit => (LabelAt s.1 l).val) (fun _ : Unit => (LabelAt s.1 r).val) =
      (fun j => (LabelAt s.1 (AtTwo l r j)).val) := by funext j; cases j <;> rfl
  rw [eq] at sup
  refine ⟨.pair l r (m+1) f u v (Nat.succ_pos _),pair_entry _ _ _ _ _ _ _ _ _ _ pr,fun o =>
    ⟨supply_typed g o,(pair_tests _ _ _ _ _ _).mpr ?_⟩⟩
  exact ⟨supply_total onto g sup o,(pair_keys g o (law o)).1,(pair_keys g o (law o)).2,
    pair_grid g o (law o) (ban o)⟩

omit onto pull in
theorem index_unique {i j : IndexTag s} (e : (LabelAt s.1 i).val = (LabelAt s.1 j).val) : i = j :=
  (Fintype.equivFin ↥s.1).symm.injective (Subtype.ext (Subtype.ext e))

theorem certify_entry [Encodable (Σ n, L n)] (real : (LabelAt s.1 P.real).val = GroundTag L)
    (cl : CompleteShelf s.1) (i : IndexTag s) :
    ∃ e : SortEntry P (ShelfLevel s) i, PrintedEntry e ∧ ∀ o, Interp (A o) (EntryCheck e) Empty.elim := by
  have step := cl (LabelAt s.1 i) ((Fintype.equivFin ↥s.1).symm i).property
  generalize eq : (LabelAt s.1 i).val = z at step
  cases step with
  | real =>
    exact ⟨.origin (index_unique (s := s) (eq.trans real.symm)),origin_entry _ _ _ _,
      fun _ => (q_const _ _ _).mpr trivial⟩
  | many g e pos sz m t =>
    obtain ⟨l,rfl,lt⟩ := earlier_index (s := s) e
    rw [← eq] at m
    exact supply_many onto pull g lt pos sz m t
  | pair a b q e f ty law ban =>
    obtain ⟨l,rfl,lt⟩ := earlier_index (s := s) e
    obtain ⟨r,rfl,rt⟩ := earlier_index (s := s) f
    rw [← eq] at law
    exact supply_pair onto pull lt rt ty law ban

end
end SparseFO
