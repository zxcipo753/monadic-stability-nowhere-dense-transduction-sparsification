module
public import SparseFO.SortRules

@[expose] public section
open Filter Function Finset
open scoped Classical
namespace SparseFO

variable {T : ℕ → Type} {I J : Type} {X : I → Type}
    {u : Ultrafilter I} {E : ∀ i, StructureOn T (X i)}

theorem mean_choose [∀ i, Nonempty (X i)] {p : ∀ i, X i → Prop}
    (h : Mean u fun i => ∃ x, p i x) : ∃ x : ∀ i, X i, Mean u fun i => p i (x i) := by
  have one (i) : ∃ x, (∃ z, p i z) → p i x := by
    by_cases g : ∃ z, p i z
    · exact ⟨g.choose,fun _ => g.choose_spec⟩
    exact ⟨Classical.ofNonempty,fun e => (g e).elim⟩
  choose x hx using one
  exact ⟨x,Eventually.mono h hx⟩

theorem mean_inj [Finite J] {a : J → Ultra u X} (h : Injective a) :
    Mean u fun i => Injective (LiftFactors a i) := by
  change ∀ᶠ i in (u : Filter I), ∀ {x y : J}, LiftFactors a i x = LiftFactors a i y → x = y
  apply eventually_all.mpr
  intro x
  apply eventually_all.mpr
  intro y
  by_cases g : x = y
  · exact Eventually.of_forall fun _ _ => g
  have diff : ¬ Mean u fun i => (a x).out i = (a y).out i := by
    intro e
    have q := (lift_equal u _ _).mpr e
    exact g (h ((Quotient.out_eq _).symm.trans (q.trans (Quotient.out_eq _))))
  exact Eventually.mono ((mean_neg u _).mpr diff) fun _ t k => (t k).elim

variable [∀ i, Nonempty (X i)]

theorem rectangle_limit {s : ℕ} {d : Bare T TwoRoles}
    (ban : Mean u fun i => ¬ RectangleOf (AtPair (E i) d) s) :
    ¬ RectangleOf (AtPair (LimitModel E u) d) s := by
  rintro ⟨a,b,ha,hb,hit⟩
  have rel : Mean u fun i => ∀ j k, AtPair (E i) d (LiftFactors a i j) (LiftFactors b i k) := by
    apply eventually_all.mpr
    intro j
    apply eventually_all.mpr
    intro k
    apply (pair_limit E u d (a j).out (b k).out).mp
    exact (show LiftPoint u (a j).out = a j from Quotient.out_eq _).symm ▸
      (show LiftPoint u (b k).out = b k from Quotient.out_eq _).symm ▸ hit j k
  obtain ⟨i,g,f,t,r⟩ := (Eventually.and ban
    (Eventually.and (mean_inj ha) (Eventually.and (mean_inj hb) rel))).exists
  exact g ⟨_,_,f,t,r⟩

theorem graph_limit (p : Bare T (J ⊕ Unit)) (a : ∀ i, J → X i) (x : ∀ i, X i) :
    RuleGraph (LimitModel E u) p (EmbedTuple u a) (LiftPoint u x) ↔
      Mean u fun i => RuleGraph (E i) p (a i) (x i) :=
  interp_two u p a (fun i => Point (x i))

theorem recovery_limit {k t : ℕ} {p : Bare T (Fin k ⊕ Unit)}
    (recov : Mean u fun i => Recovered t (RuleGraph (E i) p)) :
    Recovered t (RuleGraph (LimitModel E u) p) := by
  intro s hs a b x y ha hb he
  have transfer (v : Fin k → Ultra u X) (z : Ultra u X)
      (h : RuleGraph (LimitModel E u) p v z) :
      Mean u fun i => RuleGraph (E i) p (LiftFactors v i) (z.out i) := by
    apply (graph_limit p _ _).mp
    rwa [factors_embed,show LiftPoint u z.out = z from Quotient.out_eq _]
  have both := Eventually.and (transfer a x ha) (transfer b y hb)
  have eq : LiftPoint u x.out = LiftPoint u y.out := by
    apply (lift_equal _ _ _).mpr
    exact (Eventually.and recov both).mono fun i h => h.1 s hs _ _ _ _ h.2.1 h.2.2
      (fun j hj => congrArg (fun z : Ultra u X => z.out i) (he j hj))
  exact (Quotient.out_eq _).symm.trans (eq.trans (Quotient.out_eq _))

end SparseFO
