module
public import SparseFO.ScanCenters

@[expose] public section
open Finset Function
open scoped Classical
namespace SparseFO
noncomputable section

variable {P : Type} {q z : ℕ} {U V : Finset ℕ} {M : Ink P}

def ScanFarScan (q : ℕ) (U : Finset ℕ) (M : Ink P) : ℕ → Answer P
  | 0 => Full (SetBit M)
  | n+1 => fun G a => FarInk q U (ScanCluster M q) G a ∨ ScanFarScan q U (ScanRemainder M q) n G a

theorem scan_far_scan_form (free : z ∉ U) (available : ScanInk P (q+1) M) (n : ℕ) :
    ScanLocalForm (q+1) U (ScanFarScan q U M n) := by
  induction n generalizing M with
  | zero => exact scan_form_bit available
  | succ _ ih =>
    obtain ⟨b,c,d⟩ := scan_cluster_marks available
    exact scan_form_or (scan_covered_form free b d (scan_cluster_cover M q)) (ih c)

theorem scan_far_scan_iff (G : Canvas P) (a : ℕ → G.X) (n : ℕ)
    (small : (Touching G a U M q).card ≤ n) :
    ScanFarScan q U M n G a ↔ FarInk q U M G a := by
  induction n generalizing M with
  | zero =>
    constructor
    · rintro ⟨x,hx,m⟩
      refine ⟨x,hx,m,fun i hi near => ?_⟩
      have bad : 0 < (Touching G a U M q).card :=
        card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,x,hx,m,near⟩⟩
      omega
    exact fun ⟨x,m,h,_⟩ => ⟨x,m,h⟩
  | succ n ih =>
    rw [ScanFarScan]
    by_cases e : FarInk q U (ScanCluster M q) G a
    · obtain ⟨x,m,h,f⟩ := e
      exact iff_of_true (Or.inl ⟨x,m,h,f⟩) ⟨x,m,h.1,f⟩
    have less : (Touching G a U (ScanRemainder M q) q).card ≤ n := by
      by_cases pres : ∃ x, G.live x ∧ M G x
      · have := scan_touch_decreases G a pres e
        omega
      have eq : Touching G a U (ScanRemainder M q) q = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨_,x,hx,h,_⟩ := mem_filter.mp hi
        exact pres ⟨x,hx,h.1⟩
      simp [eq]
    dsimp only
    rw [ih less]
    constructor
    · rintro (⟨x,m,h,f⟩|⟨x,m,h,f⟩) <;> exact ⟨x,m,h.1,f⟩
    rintro ⟨x,m,h,f⟩
    by_cases c : ScanAround M (2*Span q) G x
    · exact Or.inl ⟨x,m,⟨h,c⟩,f⟩
    exact Or.inr ⟨x,m,⟨h,c⟩,f⟩

theorem scan_far_form (free : z ∉ U) (available : ScanInk P (q+1) M) :
    ScanLocalForm (q+1) U (FarInk q U M) :=
  scan_form_congr (scan_far_scan_form free available U.card)
    fun G a _ => scan_far_scan_iff G a _ (card_filter_le _ _)

/-- The tests involving the quantified variable. At V only the arguments
in V remain. A test touching an omitted variable has underlying bit false. -/
structure ScanWitnessFamily (P : Type) (q z : ℕ) (U : Finset ℕ) where
  part : Finset ℕ → GTest P
  syntaxOk : ∀ V ⊆ U, Budget (ScanInk P q) q (insert z V) (part V)
  fixed : ∀ V ⊆ U, ∀ G a, InGround G a (insert z V) → ∀ S, (∀ x, S x → G.live x) →
    CoversBalls G a (insert z V) (Radius q) S → (part V G S a ↔ Full (part V) G a)
  drop : ∀ V ⊆ U, ∀ G a, InGround G a (insert z U) →
    (∀ i ∈ U, i ∉ V → ¬ Within G.E G.live (a i) (Span q) (a z)) →
    (Full (part V) G a ↔ Full (part U) G a)

def ScanFarCase (D : ScanWitnessFamily P q z U) : Answer P :=
  fun G a => ∃ x, G.live x ∧ Full (D.part U) G (update a z x) ∧
    ∀ i ∈ U, ¬ Within G.E G.live (a i) (Span q) x

theorem scan_far_case (free : z ∉ U) (D : ScanWitnessFamily P q z U) :
    ScanLocalForm (q+1) U (ScanFarCase D) := by
  have b := D.syntaxOk ∅ (empty_subset _)
  have loc : LocalAt q {z} (D.part ∅) := by
    refine ⟨?_,D.fixed ∅ (empty_subset _)⟩
    intro G a m _ i hi j hj
    rw [mem_singleton.mp hi,mem_singleton.mp hj]
    exact within_longer (r := 0) ⟨m _ (mem_singleton_self _),rfl⟩ (Nat.zero_le _)
  have av : ScanInk P (q+1) (UnarySet z (D.part ∅)) := by
    rw [ScanInk]
    exact .given (Or.inr ⟨z,_,b,loc,rfl⟩)
  apply scan_form_congr (scan_far_form free av)
  intro G a m
  have eq (x) (hx : G.live x) (far : ∀ i ∈ U, ¬ Within G.E G.live (a i) (Span q) x) :
      UnarySet z (D.part ∅) G x ↔ Full (D.part U) G (update a z x) := by
    have toss := D.drop ∅ (empty_subset _) G _ (updated_ground m Subset.rfl z hx) (by
      intro i hi _
      rw [update_self,update_of_ne (show i ≠ z from fun e => free (e ▸ hi))]
      exact far i hi)
    refine (and_iff_right hx).trans (Iff.trans ?_ toss)
    apply budget_agree b
    intro i hi
    rw [show i = z by simpa using hi,update_self]
  exact exists_congr fun x => and_congr_right fun hx =>
    and_congr_left fun e => eq x hx e

end
end SparseFO
