module
public import SparseFO.NumberedProgram

@[expose] public section
open Function Finset
namespace SparseFO
open scoped Classical
noncomputable section
variable {n l Q b : ℕ} {P I : Type} {E : Fin n → Fin n → Prop} {S : Finset (Fin n)}
    {g : BitStore}

theorem numbered_readout (e : ShowsGraph g E) (s : Simple E) (x₀ : Fin n) (r : ScanRecipe Q l P)
    (c : BinderFiles r) (H : PrefixRun E (3*Radius Q) l S) (F : TrailStack n l)
    (h : TracksTrail g H F) (f : PinMap n P I) (v : OpenRows I) (x : Fin n) :
    rowRead (onPanel v (numericScan g b x₀ r c F (maskWord S) f)) (pinOffset (pinAt S x)) =
      columnRun x₀ (routedProgram g s b r H) S (signals v f) x := by
  induction r generalizing I S x with
  | read =>
    rw [numericScan,read_set,put_slots,row_read,routedProgram,columnRun]
    rfl
  | combine src tab ih =>
    simp only [numericScan,read_set,numbered_combine,row_read,
      fun j => ih j (c.2 j) H F h f v,routedProgram,columnRun,columns_stored]
  | any src ih =>
    simp only [numericScan,read_set,numbered_lookup,row_read,ih c H F h f v,routedProgram,
      columnRun,gather_any]
  | around z src ih =>
    simp only [numericScan,read_set,numbered_lookup,row_read,ih c H F h f v,routedProgram,
      raw_ball,columnRun]
  | @split l P J fi de src sub old child =>
    rw [numericScan,routedProgram]
    simp only [read_live,read_set]
    by_cases t : S.Nonempty
    · let A := rankLayout E S (Radius Q)
      have down (i : BlockId A) (z a) :=
        child z a (c.2.2.2 z a) _ _ (step_stack s h x₀ A i) (I := Fin (Fintype.card J))
      unfold A at down
      rw [ite_eq_left t,dite_eq_left t]
      have sig := tapped_signals c.1 S v (fun j => numericScan g b x₀ (src j) (c.2.2.1 j) F (maskWord S) f)
      simp only [fun j => old j (c.2.2.1 j) H F h f v] at sig
      simp only [trace_blocks e,array_dispatch e x₀ h _ t,numbered_fork,row_read,
        columnRun,columns_stored]
      apply congrArg (fun w => storeColumn x₀ S w x)
      funext y
      refine Eq.trans (down (blockOwner A t y) _ _ _ _ y) ?_
      simp only [freeze_signals,sig]
      rfl
    rw [ite_eq_right t,dite_eq_right t,numbered_combine,row_read,vacant,columnRun]

end
end SparseFO
