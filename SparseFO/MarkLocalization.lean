module
public import SparseFO.MarkBounds

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {P : Type} {Q l h q i : ℕ} {F : Ink P} {u : Bool}

theorem scan_around (v : Scannable Q l h true F) (d : ℕ) :
    Scannable Q l h true (ScanAround F d) := by
  obtain ⟨c,p⟩ := v
  refine ⟨3+c,fun b => ?_⟩
  obtain ⟨s,e,t⟩ := p b
  let near := fun x y => decide (Within b.E (· ∈ b.S) x d y)
  refine ⟨.around b.S near s,⟨.around _ e.1,?_⟩,?_⟩
  · intro a A ok x _
    let G := painted b A
    let R := b.S.filter fun y => runMarks s a y
    have exactR (y : Fin b.n) : y ∈ R ↔ G.live y ∧ F G y :=
      mem_filter.trans (and_congr_right fun m => e.2 a A ok y (fun _ => m))
    rw [runMarks,selectColumn]
    by_cases r : R.Nonempty
    · obtain ⟨y,my⟩ := id r
      have hh : ∃ y, G.live y ∧ F G y := ⟨y,(exactR y).mp my⟩
      let w := (numberedPick _ hh).val
      have mw : w ∈ R := (exactR w).mpr (numberedPick _ hh).property
      have eq : R.min' r = w := le_antisymm (R.min'_le _ mw)
        (numbered_pick _ hh _ ((exactR _).mp (R.min'_mem r)))
      rw [dite_eq_left r,eq]
      change decide (Within G.E G.live w d x) = true ↔ ScanAround F d G x
      rw [decide_eq_true_eq]
      have first (z : G.X) : ScanOne F G z ↔ z = w := by rw [ScanOne,dite_eq_left hh]
      exact ⟨fun p => ⟨w,(exactR _).mp mw |>.1,(first _).mpr rfl,p⟩,
        fun ⟨z,_,h,p⟩ => (first _).mp h ▸ p⟩
    rw [dite_eq_right r]
    exact iff_of_false Bool.false_ne_true (fun ⟨y,_,g,_⟩ => r ⟨y,(exactR _).mpr (scan_one g)⟩)
  rw [arrayWork,add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.succ_le_succ (board_size b))) t

/-- The sole graph-recursive operation needed by localization. -/
def ResolveLocal (Q l h : ℕ) :=
  ∀ (P : Type) (i : ℕ) (F : GTest P),
    Budget (Scannable Q l h true) Q {i} F → LocalAt Q {i} F →
    Scannable Q l h true (fun G x => Full F G (fun _ => x))

theorem scan_sets {M : Ink P → Prop} (v : ∀ A, M A → Scannable Q l h true A)
    (p : ScanSets M F) : Scannable Q l h true F := by
  induction p with
  | given t => exact v _ t
  | inter _ _ a b => exact scan_binary a b And
  | diff _ _ a b => exact scan_binary a b (fun x y => x ∧ ¬ y)
  | around d _ a => exact scan_around a d

theorem scan_available (solveLocal : ResolveLocal Q l h) (le : q ≤ Q)
    (p : ScanInk P q F) : Scannable Q l h true F := by
  induction q generalizing F with
  | zero => exact scan_given p
  | succ q ih =>
    rw [ScanInk] at p
    have sub := Nat.le_of_succ_le le
    refine scan_sets ?_ p
    rintro A (v|⟨i,T,b,g,rfl⟩)
    · exact ih sub v
    obtain ⟨c,k⟩ := solveLocal P i T (budget_raise b (fun _ => ih sub) sub) (local_raise g sub)
    refine ⟨c,fun B => ?_⟩
    obtain ⟨p,t,w⟩ := k B
    exact ⟨p,⟨t.1,fun a C e x m => (t.2 a C e x m).trans (and_iff_right (m rfl)).symm⟩,w⟩

def AtSlot (u : Bool) (i : ℕ) : Finset ℕ := if u then {i} else ∅

theorem scan_leaf (solveLocal : ResolveLocal Q l h) (t : ScanLocalLeaf P Q (AtSlot u i)) :
    Scannable Q l h u (fun G x => Full t.body G (fun _ => x)) := by
  rcases t.cert with ⟨non,b,g⟩|⟨_,M,ok,e⟩
  · have sub := t.sub
    cases u with
    | false => simp [AtSlot] at sub; exact (non.ne_empty sub).elim
    | true =>
      have eq : t.vars = {i} := by
        obtain ⟨y,hy⟩ := non
        have v : y = i := mem_singleton.mp (sub hy)
        exact Subset.antisymm sub (singleton_subset_iff.mpr (v ▸ hy))
      rw [eq] at b g
      exact solveLocal P i _ (budget_raise b (fun _ => scan_available solveLocal le_rfl) le_rfl) g
  rw [e]; exact scan_nonempty (scan_available solveLocal le_rfl ok) _

theorem scan_formula (solveLocal : ResolveLocal Q l h) {T : GTest P}
    (b : Budget (InputInk P) Q (AtSlot u i) T) :
    Scannable Q l h u (fun G x => Full T G (fun _ => x)) := by
  obtain ⟨I,fi,t,f,e⟩ := scan_localization b
  have v := scan_combine (fun j G x => Full (t j).body G (fun _ => x))
    (fun j => scan_leaf solveLocal (t j)) f
  obtain ⟨c,r⟩ := v
  refine ⟨c,fun B => ?_⟩
  obtain ⟨p,y,w⟩ := r B
  refine ⟨p,⟨y.1,?_⟩,w⟩
  intro a A ok x m
  apply (y.2 a A ok x m).trans
  exact (e (painted B A) (fun _ => x) (by
    intro j hj; cases u <;> simp [AtSlot] at hj; exact m rfl)).symm

end
end SparseFO
