module
public import SparseFO.ScanWitness

@[expose] public section
open Finset Function
open scoped Classical
namespace SparseFO
noncomputable section

variable {P : Type} {q : ℕ} {U : Finset ℕ} {F : GTest P}

/-- Index q counts the levels still available. Each descent divides the
distance allowance by eight. At the last level both budgets equal one. -/
theorem scan_localization (b : Budget (InputInk P) q U F) : ScanLocalForm q U (Full F) := by
  induction b with
  | @eq q i j =>
    refine scan_form_atom Subset.rfl (by simp) .eq
      (local_pair ?_ (fun _ _ _ _ _ _ => Iff.rfl))
    intro G a m eq
    exact within_longer (r := 0) ⟨m _ (by simp),eq⟩ (Nat.zero_le _)
  | @adj q i j =>
    refine scan_form_atom Subset.rfl (by simp) .adj
      (local_pair ?_ (fun _ _ _ _ _ _ => Iff.rfl))
    intro G a m e
    exact within_longer (r := 1) (Or.inr ⟨m j (by simp),a i,⟨m i (by simp),rfl⟩,e⟩) (span_pos q)
  | dist le => exact scan_form_distance _ (by simp) (by simp) le
  | mark h => exact scan_form_ink (scan_input h) (mem_singleton_self _)
  | neg _ ih => exact scan_form_neg ih
  | all _ ih => exact scan_form_all ih
  | ex free _ ih => exact scan_local_exists free ih
  | enlarge sub _ ih => exact scan_form_larger ih sub

end
end SparseFO
