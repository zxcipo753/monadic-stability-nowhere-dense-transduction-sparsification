module
public import SparseFO.UnrollKeys

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] {m w : ℕ}
    (c : SymbolIndex L) (x : Fin m)

/-- Read unary arguments and scan the possible keys. This pass never
consults an input relation. The second component measures the traversal
and the comparisons, separately from emitting the requested gates. -/
def unrollForm : FormulaCode → List (Fin m) → Request L m × ℕ
  | .eq i j,v =>
    let t := compareDigits (Lookup x v i).val (Lookup x v j).val
    (reqLit t.1,readIndex m i + readIndex m j + t.2 + 1)
  | .rel r l,v =>
    let t := unrollKeys c r (ArgsAt x v l) (inputKeys L m)
    (t.1,readArgs m l + t.2 + 2*(r+1) + 1)
  | .neg p,v =>
    let t := unrollForm p v
    (.neg t.1,t.2+1)
  | .both p q,v =>
    let a := unrollForm p v
    let b := unrollForm q v
    (.both a.1 b.1,a.2+b.2+1)
  | .bind _ _ p,v =>
    let t := unrollForm p (x::v)
    (t.1,t.2+2*(m+2))
  | .ex p,v =>
    let t := unrollAny (fun y => unrollForm p (y::v)) (List.finRange m)
    (t.1,t.2+(m+1)*(4*(m+2)))

omit [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] in
theorem scans_sum {α : Type} (l : List α) (f : α → Bool × ℕ) :
    (ScanValues (l.map f)).2 = (l.map fun y => (f y).2).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons,ScanValues,List.sum_cons,ih]

theorem unroll_form (p : FormulaCode) (v : List (Fin m)) :
    (unrollForm c x p v).1 = reqFormula c x p v ∧
    (unrollForm c x p v).2 = (tapeEval (keyLines c (inputKeys L m)) x p v).2 := by
  induction p generalizing v with
  | eq i j =>
    refine ⟨congrArg reqLit (Bool.eq_iff_iff.mpr ?_),rfl⟩
    exact (compare_digits (Lookup x v i).val (Lookup x v j).val).1.trans
      (Fin.val_inj.trans decide_eq_true_iff.symm)
  | rel r l =>
    obtain ⟨h,t⟩ := unroll_keys c r (ArgsAt x v l) (inputKeys L m)
    exact ⟨h,by simp only [unrollForm,tapeEval,t]⟩
  | neg _ ih | bind _ _ _ ih =>
    simp only [unrollForm,tapeEval,reqFormula,(ih _).1,(ih _).2,and_self]
  | both _ _ ih jh =>
    simp only [unrollForm,tapeEval,reqFormula,(ih _).1,(ih _).2,(jh _).1,(jh _).2,and_self]
  | ex p ih =>
    simp only [unrollForm,reqFormula,(unroll_any _ _).1,(unroll_any _ _).2,
      tapeEval,scans_sum,(ih _).1,(ih _).2,and_self]

theorem unroll_cost (a : Fits L w) (p : FormulaCode) (v : List (Fin m)) :
    (unrollForm c x p v).2 ≤ (evalBudget (recordsBound c w) p).atSize m := by
  rw [(unroll_form c x p v).2]
  exact tape_cost _ _ _ (key_lines c a m) p v

end SparseFO
