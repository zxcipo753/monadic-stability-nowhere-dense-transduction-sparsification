module
public import SparseFO.CarryLists

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J : Type} {n m : ℕ}
    {D : PoolData L X}

variable [∀ k, Countable (L k)] (A : ∀ o, StructureOn L (X o)) (j : ℕ → PoolJob)
    (fair : FairPool j)
include fair

theorem carry_pair {u : TwoRoles → Bare (PoolLang L) Unit}
    (c : ∀ i, TagCode (WholePool A j) (u i)) (leg : ∀ i, PoolTags (WholePool A j) (u i))
    {d : Bare L (TagSlots c)} (st : SaturatedRoles (SpecOf c) A d)
    (exclude : ∃ s, NoGrid A (SpecOf c) d s) :
    Carried (WholePool A j) (BuiltSort (SpecOf c) A d (SamePicks (SpecOf c))) := by
  let D := WholePool A j
  obtain ⟨p,h⟩ := read_up A j c d
  obtain ⟨s,ban⟩ := exclude
  have typed := lift_typed c (A := A) (d := d) (p := p) h
  have omitGrid (o) : ¬ RectangleOf (fun x y => Interp (D o) p (AtTwo x y)) s := by
    rintro ⟨a,b,ha,hb,e⟩
    choose x t f using fun i j => (h o _).mp (e i j)
    apply ban o
    exact ⟨x,f,fun i j k l => ⟨(pick_eq c (t i j) (t k l) (.inl ())).trans ha.eq_iff,
      (pick_eq c (t i j) (t k l) (.inr ())).trans hb.eq_iff⟩⟩
  obtain ⟨m,f⟩ := (leg (.inl ())).2
  obtain ⟨k,g⟩ := (leg (.inr ())).2
  have ok : ∀ᶠ n in atTop, PairReady D n s p := by
    filter_upwards [eventually_ge_atTop (max m k)] with n le
    refine ⟨?_,omitGrid⟩
    intro o v a i
    rcases i with ⟨⟩|⟨⟩
    · exact (f o _ (typed o v a _)).trans ((le_max_left _ _).trans le)
    exact (g o _ (typed o v a _)).trans ((le_max_right _ _).trans le)
  obtain ⟨n,w⟩ := whole_pair A j fair p ok
  let b := PoolGraph L n TwoRoles
  have law (o) : ImageLaw (D o) p (ExactPair _) b :=
    ⟨fun a x z => ((w o).1 a x z).1,(w o).2.1,
      fun a v x y z l => ((w o).2.2 a v x y z l).trans (exact_pair _ a v).symm⟩
  refine ⟨ImageTag b,⟨.pairs _ _ p b (leg (.inl ())).1 (leg (.inr ())).1
    ⟨s,?_⟩ ?_ ?_,n+1,?_⟩,_,join_spec c st h law (SamePicks (SpecOf c))
    (fun _ _ _ _ _ e u _ _ => (exact_pair _ _ _).trans (picks_eq c e u).symm)⟩
  · rintro _ _ ⟨o,a⟩; cases a; exact omitGrid o
  · rintro _ _ ⟨o,a⟩; cases a
    exact fun x y r => ⟨typed o (AtTwo x y) r (.inl ()),typed o (AtTwo x y) r (.inr ())⟩
  · rintro _ _ ⟨o,a⟩; cases a; exact law o
  rintro o x ⟨v,t⟩
  exact ((w o).1 v x t).2.le

omit fair in
theorem root_spec : Describes (RootCode A j) = RealPresentation X := by
  unfold Describes RealPresentation
  simp only [ReadsTag,RootCode,RuleGraph,Interp,RealSat,comp_apply,Sum.elim_inl,Sum.elim_inr,Point]
  congr 1
  · funext o a; simp
  funext o a b; simp [eq_comm]

theorem carry_sort {v : Presented X} (h : AdmissibleSort A v) : Carried (WholePool A j) v := by
  induction h with
  | real => exact ⟨_,ground_legal A j,_,root_spec A j⟩
  | list v d r _ pos sz s e ih =>
    obtain ⟨l,t,c,rfl⟩ := ih
    exact carry_list A j fair c t pos sz s e
  | pair u p _ st e ih =>
    unfold Carried at ih
    choose l t c g using ih
    have eq : SpecOf c = u := funext g
    subst u
    exact carry_pair A j fair c t st e

end
end SparseFO
