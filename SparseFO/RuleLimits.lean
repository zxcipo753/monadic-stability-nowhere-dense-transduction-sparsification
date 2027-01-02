module
public import SparseFO.RuleTransfer

@[expose] public section
open Filter Function Finset
open scoped Classical
namespace SparseFO

variable {T : ℕ → Type} {I A : Type} {X W : I → Type}
    {u : Ultrafilter I} {E : ∀ i, StructureOn T (X i)}
    {q : ∀ i, (A → W i) → X i} [Finite A] [∀ i, Nonempty (X i)] [∀ i, Nonempty (W i)]

theorem rules_limit (a : SortRule T) (x : ∀ i, X i)
    (h : Mean u fun i => ByRule (E i) (q i) a (x i)) :
    ByRule (LimitModel E u) (LiftCode u q) a (LiftPoint u x) := by
  induction a generalizing x with
  | real =>
    simp only [ByRule] at h ⊢
    obtain ⟨w,hw⟩ := mean_choose h
    exact ⟨LiftPoint u w,(lift_code u q (fun i _ => w i)).trans ((lift_equal u _ _).mpr hw)⟩
  | pair a b s d g ia ib =>
    simp only [ByRule,Mean,eventually_and] at h ⊢
    obtain ⟨y,hy⟩ := mean_choose h.2
    obtain ⟨z,hz⟩ := mean_choose hy
    simp only [Mean,eventually_and] at hz
    refine ⟨rectangle_limit h.1,_,_,ia y hz.1,ib z hz.2.1,
      (pair_limit E u d y z).mpr hz.2.2.1,?_⟩
    intro w
    have e : AtTwo (LiftPoint u y) (LiftPoint u z) =
        EmbedTuple u (fun i => AtTwo (y i) (z i)) := by funext i; cases i <;> rfl
    rw [e,← show LiftPoint u w.out = w from Quotient.out_eq _,graph_limit,lift_equal]
    exact eventually_congr (hz.2.2.2.mono fun i t => t (w.out i))
  | many a k t g ih =>
    simp only [ByRule,Mean,eventually_and] at h ⊢
    obtain ⟨v,hv⟩ := mean_choose (X := fun i => Fin k → X i) h.2.2.2
    simp only [Mean,eventually_and,eventually_all] at hv
    exact ⟨h.1.exists.choose_spec,h.2.1.exists.choose_spec,recovery_limit h.2.2.1,
      EmbedTuple u v,fun j => ih (fun i => v i j) (hv.1 j),(graph_limit g v x).mpr hv.2⟩

end SparseFO
