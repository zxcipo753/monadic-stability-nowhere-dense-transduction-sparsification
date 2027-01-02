module
public import SparseFO.VisitChildren

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} [Fintype (L 0)] [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    {K : Structures L} {k : ℕ} (c : SymbolIndex L)
    (fin : ∀ X D, K X D → Finite X) (low : HalfStable K)

include fin low in
theorem extend_visits (a : Fits L (k+2)) {cut : ℕ} {g : LadderBook L}
    (good : ∀ X D, Gamma g X D → PassesAt (UniversalSchedule a) D cut)
    (sub : ∀ X D, PiecesOf K X D → Nonempty X → Gamma g X D)
    (plan : VisitScheme (StepSymbol L (outputNames (UniversalSchedule a) cut)) k)
    (run : RunsWithin plan (PiecesOf (PrefixSteps (UniversalSchedule a) cut K))) :
    RunsWithin (VisitScheme.extend c a cut plan) K := by
  intro ε pos
  obtain ⟨C,p,t⟩ := all_prefix_rows c fin low a pos
  obtain ⟨M,d,h⟩ := visit_children fin low good sub a plan run pos
  refine ⟨Fintype.card (SymbolSet L)+(C+M),by positivity,?_⟩
  intro m R mem
  obtain ⟨v,y,b⟩ := t m R mem
  obtain ⟨u,j,l,e⟩ := h m R mem
  refine ⟨denseEntries L m + ∑ i, (v i + u i),?_,?_⟩
  · rw [visitTree]; exact ⟨v,u,j,y,l,rfl⟩
  have z : (↑(k+1:ℕ):ℝ)+2+ε = (k:ℝ)+3+ε := by push_cast; ring
  rw [Nat.cast_add,Nat.cast_sum,show (↑(k+1:ℕ):ℝ)+3+ε = (↑(k+1:ℕ):ℝ)+2+ε+1 by ring]
  apply charge_prefixes (by positivity) (by positivity) (dense_visit_bound a m pos)
  intro i
  rw [Nat.cast_add,add_mul]
  exact add_le_add (b i) (z.symm ▸ e i)

include c fin low in
theorem arity_visits (a : Fits L (k+1)) :
    ∃ plan : VisitScheme L k, RunsWithin plan K := by
  induction k generalizing L K with
  | zero => exact ⟨_,binary_visits c fin low a⟩
  | succ k ih =>
    let _ : ∀ n, Finite (L n) := fun n => Finite.of_injective
      (fun u : L n => (⟨n,u⟩ : Σ n, L n)) (fun _ _ e => eq_of_heq (Sigma.mk.inj e).2)
    obtain ⟨g,h⟩ := stable_envelope (pieces_stable fin (half_to_bounds fin low))
    obtain ⟨cut,good⟩ := scheduled_description a g
    have sub := fun X D (j : PiecesOf K X D) (p : Nonempty X) => h X D p j
    let S := UniversalSchedule a
    let T := StepSymbol L (outputNames S cut)
    let J := PrefixSteps S cut K
    obtain ⟨arity,size,stable,_⟩ := recursive_input (by omega) (fits_arity a) fin low
      (common_decoder good sub)
    have small : Fits T (k+1) := by
      intro n r
      have z := arity (n+1) r
      omega
    let _ : Finite (Σ n, T n) := size
    let _ : Finite (T 0) := Finite.of_injective
      (fun r : T 0 => (⟨0,r⟩ : Σ n, T n)) (fun _ _ e => eq_of_heq (Sigma.mk.inj e).2)
    let _ := finite_positive T
    let _ := Fintype.ofFinite (T 0)
    let _ := Fintype.ofFinite (SymbolSet T)
    let _ := Fintype.ofFinite (PositiveSymbols T)
    let _ := Encodable.ofCountable (Σ n, T n)
    let _ := Encodable.ofCountable (PositiveSymbols T)
    let c' : SymbolIndex T := ⟨Encodable.encode,Encodable.encode_injective⟩
    have f : ∀ X D, J X D → Finite X := prefix_steps_finite
    have lo := bounds_to_half (pieces_stable f (half_to_bounds f stable))
    obtain ⟨plan,b⟩ := ih c' (pieces_finite f) lo small
    exact ⟨_,extend_visits c fin low a good sub plan b⟩

end
end SparseFO
