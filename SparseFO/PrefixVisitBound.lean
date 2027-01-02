module
public import SparseFO.InstalledPrefix

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} [Fintype (L 0)] [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    {K : Structures L} {w : ℕ} (c : SymbolIndex L) (a : Fits L w)
    (fin : ∀ X D, K X D → Finite X) (low : HalfStable K)

def VisitsOn {m : ℕ} (x : Fin m) (R : InputFamily L m) (v : ℕ) :=
  let j := codeIndex c a x (sendInput R)
  RealizedPrefix (UniversalSchedule a) j c (loadInput c x (sendInput R)) x v

include fin low in
theorem prefix_visit_bound {ε : ℝ} (pos : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ m (x : Fin m) (R : InputFamily L m), PiecesOf K _ (inputFamily R) →
    ∃ v, VisitsOn c a x R v ∧ (v:ℝ) ≤ A*((m:ℝ)+2)^(2+ε) := by
  have lo := pieces_stable fin (half_to_bounds fin low)
  obtain ⟨g,sub⟩ := stable_envelope lo
  let k := Cutoff c g a
  have d := half_pos pos
  obtain ⟨C,cc,count⟩ := interval_schedule c a (pieces_finite fin) (bounds_to_half lo) d
  choose A B ca cb h using fun j : Fin (k+1) =>
    install_prefix c a fin low (UniversalSchedule a) j.val d
  let W := fun j => A j+C*B j
  have cost (j) : 0 ≤ W j := add_nonneg (ca j) (mul_nonneg cc (cb j))
  refine ⟨∑ j, W j,sum_nonneg (fun j _ => cost j),?_⟩
  intro m x R mem
  let t := loadInput c x (sendInput R)
  let i := codeIndex c a x (sendInput R)
  have f : FirstPass (UniversalSchedule a) (inputFamily R) i := code_index c a x R
  let j : Fin (k+1) := ⟨i,Nat.lt_succ_of_le (f.2 k (cutoff_valid c g a _ _ (sub _ _ ⟨x⟩ mem)))⟩
  have e : tapeModel c t x = inputFamily R := load_correct c x R
  obtain ⟨v,p,b⟩ := h j m x t (e.symm ▸ mem) (e.symm ▸ f)
  have z := combine_prefix_price (ca j) (cb j) d (count m x R mem) b
  rw [add_halves] at z
  exact ⟨v,p,z.trans (mul_le_mul_of_nonneg_right
    (single_le_sum (f := W) (fun i _ => cost i) (mem_univ j)) (by positivity))⟩

/-- Take the least witnessed price so the quantity being bounded does
not depend on a choice of slack. -/
def prefixMinimum {m : ℕ} (x : Fin m) (R : InputFamily L m) :=
  sInf {v | VisitsOn c a x R v}

include fin low in
theorem minimum_realized {m : ℕ} (x : Fin m) (R : InputFamily L m)
    (h : PiecesOf K _ (inputFamily R)) :
    VisitsOn c a x R (prefixMinimum c a x R) := by
  obtain ⟨_,_,t⟩ := prefix_visit_bound c a fin low (by norm_num : (0:ℝ)<1)
  obtain ⟨v,p,_⟩ := t _ x R h
  exact Nat.sInf_mem (s := {v | VisitsOn c a x R v}) ⟨v,p⟩

end
end SparseFO
