module
public import SparseFO.ScriptColumns

@[expose] public section
open Function Finset
namespace SparseFO
/-- The program is data. Its size constant is needed only in the
correctness proof and is erased when evaluating the constructor. -/
structure CertifiedColumn {P : Type} (Q l h : ℕ) (u : Bool) (F : Ink P) where
  program : ScanRecipe Q l P
  bound : ∃ c, MakesColumn u F program c h

variable {P I : Type} {Q l h : ℕ} {u : Bool} {F G : Ink P}

def compileSource (s : ColorSource F) : CertifiedColumn Q l h true F := by
  rcases s with ⟨i,rfl⟩
  refine ⟨.read i,1,fun b => ?_⟩
  rw [buildOn,buildScan]
  exact ⟨⟨.read _ _,fun _ _ t x m => t i x (m rfl)⟩,
    by rw [arrayWork,one_mul]; exact Nat.succ_le_succ (rank_board b)⟩

def compileAny (v : CertifiedColumn Q l h true F) (u : Bool) :
    CertifiedColumn Q l h u (fun A _ => ∃ y, A.live y ∧ F A y) where
  program := .any v.program
  bound := by
    obtain ⟨c,t⟩ := v.bound
    refine ⟨2+c,fun b => ?_⟩
    rw [buildOn,buildScan]
    obtain ⟨e,g⟩ := t b
    refine ⟨⟨.any _ e.1,?_⟩,?_⟩
    · intro a A ok _ _
      rw [runMarks,decide_eq_true_eq]
      exact exists_congr fun x => and_congr_right fun m => e.2 a A ok x (fun _ => m)
    rw [arrayWork,add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.succ_le_succ (rank_board b))) g

def compileBall (v : CertifiedColumn Q l h true F) (d : ℕ) :
    CertifiedColumn Q l h true (ScanAround F d) where
  program := .around d v.program
  bound := by
    classical
    let p := v.program
    obtain ⟨c,g⟩ := v.bound
    refine ⟨3+c,fun b => ?_⟩
    obtain ⟨e,t⟩ := g b
    let s := buildScan b.simple p b.path
    rw [buildOn,buildScan,rank_ball]
    refine ⟨⟨.around _ e.1,?_⟩,?_⟩
    · intro a A ok x _
      let G := rankPaint b A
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
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.succ_le_succ (rank_board b))) t

def compileJoin [Fintype I] [DecidableEq I] (f : I → Ink P) (s : ∀ i, CertifiedColumn Q l h u (f i))
    (t : (I → Bool) → Bool)
    (ok : ∀ (A : Canvas P) x, (u = true → A.live x) → ∀ v, (∀ i, v i = true ↔ f i A x) →
      (t v = true ↔ F A x)) : CertifiedColumn Q l h u F where
  program := .combine (fun i => (s i).program) t
  bound := by
    classical
    let _ : DecidableEq I := Classical.typeDecidableEq _
    choose c good using fun i => (s i).bound
    refine ⟨Fintype.card I + Fintype.card (I → Bool) + ∑ i, c i,fun b => ?_⟩
    rw [buildOn,buildScan]
    refine ⟨⟨.combine _ (fun i => (good i b).1.1),?_⟩,?_⟩
    · intro a A z x m
      rw [runMarks]
      exact ok (rankPaint b A) x m _ fun i => (good i b).1.2 a A z x m
    rw [arrayWork,add_mul _ _ (b.W 0+1),sum_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.succ_le_succ (rank_board b)))
      (sum_le_sum fun i _ => (good i b).2)

def compilePair (s : CertifiedColumn Q l h true F) (t : CertifiedColumn Q l h true G)
    (flip : Bool) : CertifiedColumn Q l h true
      (fun A x => F A x ∧ (if flip then ¬ G A x else G A x)) := by
  let f : Bool → Ink P := fun i => if i then F else G
  let p : ∀ i, CertifiedColumn Q l h true (f i) := fun i => by
    cases i <;> [exact t; exact s]
  refine compileJoin f p (fun v => v true && (if flip then !v false else v false)) ?_
  intro A x _ v e
  have l : v true = true ↔ F A x := e true
  have r : v false = true ↔ G A x := e false
  cases flip <;> simp [l,r,← Bool.not_eq_true]

end SparseFO
