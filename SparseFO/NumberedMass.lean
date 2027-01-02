module
public import SparseFO.NumberedProgram

@[expose] public section
open Function Finset
namespace SparseFO
open scoped Classical
noncomputable section
variable {n l Q b : ℕ} {P I : Type} {E : Fin n → Fin n → Prop} {S : Finset (Fin n)}
    {g : BitStore}

theorem numbered_mass {W : Type} (e : ShowsGraph g E) (s : Simple E) (x₀ : Fin n) (r : ScanRecipe Q l P)
    (c : BinderFiles r) (H : PrefixRun E (3*Radius Q) l S) (F : TrailStack n l)
    (h : TracksTrail g H F) (f : PinMap n P I) (t : PinMap n P W) :
    panelMass (numericScan g b x₀ r c F (maskWord S) f) =
      panelMass (lowerRows x₀ (routedProgram g s b r H) S t) := by
  induction r generalizing I S W with
  | read =>
    rw [numericScan,read_set,routedProgram,lowerRows,put_mass _ _ _ 2 (fun _ => rfl),
      put_mass _ _ _ 2 (fun _ => rfl)]
  | combine src tab ih =>
    simp only [numericScan,read_set,numbered_combine_mass,fun j => ih j (c.2 j) H F h f t,
      routedProgram,lowerRows,combine_mass,Fintype.card_fun]
  | any src ih =>
    rw [numericScan,read_set,routedProgram,lowerRows,numbered_lookup_mass,lookup_mass,ih c H F h f t]
  | around z src ih =>
    rw [numericScan,read_set,routedProgram,lowerRows,numbered_lookup_mass,lookup_mass,ih c H F h f t]
  | @split l P J fi de src sub old child =>
    rw [numericScan,routedProgram]
    simp only [read_live,read_set]
    by_cases a : S.Nonempty
    · rw [ite_eq_left a,dite_eq_left a]
      simp only [trace_blocks e,array_dispatch e x₀ h _ a,numbered_fork_mass,
        lowerRows,fork_mass,fun j => old j (c.2.2.1 j) H F h f t]
      refine congrArg₂ Nat.add rfl (congrArg₂ Nat.add (congrArg₂ Nat.add rfl ?_) rfl)
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro z _
      refine sum_congr (by ext; simp) ?_
      intro y _
      exact child z y (c.2.2.2 z y) _ _ (step_stack s h x₀ _ i) _ _
    rw [ite_eq_right a,dite_eq_right a,vacant,lowerRows,numbered_combine_mass,combine_mass]
    simp

end
end SparseFO
