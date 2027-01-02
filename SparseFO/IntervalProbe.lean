module
public import SparseFO.ZDenseExponent

@[expose] public section
open Function Finset
namespace SparseFO

/-- Dyadic intervals are half-open. The root may extend beyond the
last tuple. Only an occupied node can cause a pair of child probes. -/
def probeTree (ask : ℕ → ℕ → Bool) : ℕ → ℕ → List ℕ × ℕ
  | 0,l => (if ask l (l+1) then [l] else [],1)
  | h+1,l =>
    if ask l (l+2^(h+1)) then
      let a := probeTree ask h l
      let b := probeTree ask h (l+2^h)
      (a.1++b.1,1+a.2+b.2)
    else ([],1)

def Occupied (P : ℕ → Prop) (ask : ℕ → ℕ → Bool) :=
  ∀ l u, ask l u = true ↔ ∃ i, l ≤ i ∧ i < u ∧ P i

variable {P : ℕ → Prop} {ask : ℕ → ℕ → Bool} (good : Occupied P ask)
include good

theorem probe_mem (h l i : ℕ) :
    i ∈ (probeTree ask h l).1 ↔ l ≤ i ∧ i < l+2^h ∧ P i := by
  induction h generalizing l with
  | zero =>
    rw [probeTree]
    split
    next e =>
      obtain ⟨j,a,b,p⟩ := (good _ _).mp e
      simp only [List.mem_singleton,pow_zero]
      have : j = l := by omega
      subst j
      exact ⟨fun t => by subst i; exact ⟨le_rfl,by omega,p⟩,fun t => by omega⟩
    next e =>
      simp only [List.not_mem_nil,pow_zero,false_iff]
      exact fun t => e ((good _ _).mpr ⟨i,t⟩)
  | succ h ih =>
    rw [probeTree]
    split
    · simp only [List.mem_append,ih,pow_succ]
      constructor
      · rintro (⟨a,b,p⟩|⟨a,b,p⟩) <;> exact ⟨by omega,by omega,p⟩
      rintro ⟨a,b,p⟩
      by_cases t : i < l+2^h
      · exact .inl ⟨a,t,p⟩
      exact .inr ⟨by omega,by omega,p⟩
    next e =>
      simp only [List.not_mem_nil,false_iff]
      exact fun t => e ((good _ _).mpr ⟨i,t⟩)

theorem probe_order (h l : ℕ) : (probeTree ask h l).1.Pairwise (· < ·) := by
  induction h generalizing l with
  | zero => rw [probeTree]; split <;> simp
  | succ h ih =>
    rw [probeTree]
    split
    · refine List.pairwise_append.mpr ⟨ih _,ih _,?_⟩
      intro x mx y my
      exact lt_of_lt_of_le ((probe_mem good _ _ _).mp mx).2.1 ((probe_mem good _ _ _).mp my).1
    exact List.Pairwise.nil

theorem probe_calls (h l : ℕ) :
    (probeTree ask h l).2 ≤ 1+2*h*(probeTree ask h l).1.length := by
  induction h generalizing l with
  | zero => simp [probeTree]
  | succ h ih =>
    rw [probeTree]
    split
    next e =>
      obtain ⟨x,a,b,p⟩ := (good _ _).mp e
      rw [pow_succ] at b
      have hit : x ∈ (probeTree ask h l).1 ++ (probeTree ask h (l+2^h)).1 := by
        rw [List.mem_append,probe_mem good,probe_mem good]
        by_cases t : x < l+2^h
        · exact .inl ⟨a,t,p⟩
        exact .inr ⟨by omega,by omega,p⟩
      have pos := List.length_pos_of_mem hit
      rw [List.length_append] at pos
      have left := ih l
      have right := ih (l+2^h)
      simp only [List.length_append,Nat.mul_succ,add_mul,mul_add]
      omega
    simp

end SparseFO
