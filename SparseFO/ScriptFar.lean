module
public import SparseFO.ScriptPartitions

@[expose] public section
open Function Finset
namespace SparseFO
variable {P : Type} {q z : ℕ} {U : Finset ℕ} {M : Ink P}

abbrev ActiveScript (D : ScanWitnessFamily P q z U) :=
  ∀ V ⊆ U, TestScript (ColumnScript P q) q (insert z V) (D.part V)

def farScript (free : z ∉ U) :
    {M : Ink P} → ColumnScript P (q+1) M → (n : ℕ) →
      LocalScript (q+1) U (ScanFarScan q U M n)
  | _,b,0 => scriptBit b
  | M,b,n+1 =>
    let c := ColumnStep.around (q := q) (C := ColumnScript P q) (2*Span q) b
    scriptOr (localCoverScript free (ColumnStep.inter b c) (ColumnStep.around (3*Span q) b)
      (scan_cluster_cover M q)) (farScript free (M := ScanRemainder M q) (ColumnStep.diff b c) n)

def completeFarScript (free : z ∉ U) (available : ColumnScript P (q+1) M) :
    LocalScript (q+1) U (FarInk q U M) :=
  scriptConvert (farScript free available U.card)
    fun G a _ => by classical exact scan_far_scan_iff G a _ (card_filter_le _ _)

def farCaseScript (free : z ∉ U) (D : ScanWitnessFamily P q z U) (code : ActiveScript D) :
    LocalScript (q+1) U (ScanFarCase D) := by
  have b := code ∅ (empty_subset _)
  have loc : LocalAt q {z} (D.part ∅) := by
    refine ⟨?_,D.fixed ∅ (empty_subset _)⟩
    intro G a m _ i hi j hj
    rw [mem_singleton.mp hi,mem_singleton.mp hj]
    exact within_longer (r := 0) ⟨m _ (mem_singleton_self _),rfl⟩ (Nat.zero_le _)
  have av : ColumnScript P (q+1) (UnarySet z (D.part ∅)) := by
    exact ColumnStep.test z b loc
  apply scriptConvert (completeFarScript free av)
  intro G a m
  have eq (x) (hx : G.live x) (far : ∀ i ∈ U, ¬ Within G.E G.live (a i) (Span q) x) :
      UnarySet z (D.part ∅) G x ↔ Full (D.part U) G (update a z x) := by
    have toss := D.drop ∅ (empty_subset _) G _ (updated_ground m Subset.rfl z hx) (by
      intro i hi _
      rw [update_self,update_of_ne (show i ≠ z from fun e => free (e ▸ hi))]
      exact far i hi)
    refine (and_iff_right hx).trans (Iff.trans ?_ toss)
    apply budget_agree (script_budget b (fun _ => script_ink))
    intro i hi
    rw [show i = z by simpa using hi,update_self]
  exact exists_congr fun x => and_congr_right fun hx =>
    and_congr_left fun e => eq x hx e

end SparseFO
