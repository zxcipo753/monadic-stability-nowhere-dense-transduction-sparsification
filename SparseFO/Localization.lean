module
public import SparseFO.WitnessTests

@[expose] public section
open Finset
open scoped Classical
namespace SparseFO

variable {P : Type} {q : ℕ} {U : Finset ℕ} {F : GTest P}

/-- Index q counts the levels still available. Each descent divides the
distance allowance by eight. At the last level both budgets equal one. -/
theorem localization (b : Budget (InputInk P) q U F) : LocalForm q U (Full F) := by
  induction b with
  | @eq q i j =>
    refine form_atom Subset.rfl (by simp) .eq
      (local_pair ?_ (fun _ _ _ _ _ _ => Iff.rfl))
    intro G a m eq
    exact within_longer (r := 0) ⟨m _ (by simp),eq⟩ (Nat.zero_le _)
  | @adj q i j =>
    refine form_atom Subset.rfl (by simp) .adj
      (local_pair ?_ (fun _ _ _ _ _ _ => Iff.rfl))
    intro G a m e
    exact within_longer (r := 1) (Or.inr ⟨m j (by simp),a i,⟨m i (by simp),rfl⟩,e⟩) (span_pos q)
  | dist le => exact form_distance _ (by simp) (by simp) le
  | mark h => exact form_ink (available_input h) (mem_singleton_self _)
  | neg _ ih => exact form_neg ih
  | all _ ih => exact form_all ih
  | ex free _ ih => exact local_exists free ih
  | enlarge sub _ ih => exact form_larger ih sub

/-- The normal form and the validity of each local oracle query are
uniform across graphs. Marks are frozen when restricting to an induced graph. -/
theorem local_query (b : Budget (Available P q) q U F)
    (l : LocalAt q U F) (G : Canvas P) (a c : ℕ → G.X)
    (m : InGround G a U) (e : ∀ i ∈ U, a i = c i) (S : G.X → Prop)
    (sub : ∀ x, S x → G.live x) (balls : CoversBalls G a U (Radius q) S) :
    F G S c ↔ Full F G a :=
  (budget_agree b G S e).symm.trans (l.fixed G a m S sub balls)

end SparseFO
