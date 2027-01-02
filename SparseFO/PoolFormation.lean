module
public import SparseFO.ImageSorts

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J : Type} {n m : ℕ}
    {D : PoolData L X}

def GroundTag (L : ℕ → Type) : Bare (PoolLang L) Unit :=
  .atom (k := 1) (.inr (.inl (false,0))) (fun _ => ())

def GroundRel (k : ℕ) (r : L k) : Bare (PoolLang L) (Fin k) := .atom (.inl r) id

def LowTag (D : PoolData L X) (p : Bare (PoolLang L) Unit) :=
  ∃ n, ∀ o x, InsideTag (D o) p x → LevelAt x ≤ n

def PoolTags (D : PoolData L X) (p : Bare (PoolLang L) Unit) :=
  LegalTag (RealFamily D) (GroundTag L) p ∧ LowTag D p

variable [∀ k, Countable (L k)] (A : ∀ o, StructureOn L (X o)) (j : ℕ → PoolJob)

theorem ground_tag (o : Ω) (x) :
    InsideTag (WholePool A j o) (GroundTag L) x ↔ ∃ a, x = Sum.inl a :=
  whole_agree A j (n := 0) (k := 1) (.inr (.inl (false,0))) (by simp [KeyOf]) o (fun _ => x)

theorem ground_rel (o : Ω) (k : ℕ) (r : L k) (v) :
    Interp (WholePool A j o) (GroundRel k r) (Sum.inl ∘ v) ↔ A o k r v := by
  refine (whole_agree A j (n := 0) (.inl r) (by simp [KeyOf]) o (Sum.inl ∘ v)).trans ?_
  exact ⟨fun ⟨a,e,h⟩ => (show a = v from funext fun i => Sum.inl.inj (congrFun e i)) ▸ h,
    fun h => ⟨_,rfl,h⟩⟩

theorem ground_legal : PoolTags (WholePool A j) (GroundTag L) := by
  refine ⟨.base,0,?_⟩
  intro o x h
  obtain ⟨_,rfl⟩ := (ground_tag A j o x).mp h
  exact le_rfl

theorem formation_between (fair : FairPool j) (K : Structures (PoolLang L))
    (sub : ∀ o, K _ (WholePool A j o))
    (sup : ∀ W E, K W E → PoolTheory (WholePool A j) W E) :
    SortFormation K (PoolTags (WholePool A j)) := by
  let F := WholePool A j
  constructor
  · rintro k t p d r ⟨leg,m,h⟩ pos sz typed eq recov
    have ok : ∀ᶠ n in atTop, ListReady F n t d r := by
      filter_upwards [eventually_ge_atTop m] with n ge
      exact ⟨pos,sz,fun o v hv i => (h o _ (typed _ _ (sub o) v hv i)).trans ge,
        fun o => eq _ _ (sub o),fun o => recov _ _ (sub o)⟩
    obtain ⟨n,ge,w,_⟩ := whole_list A j m fair d r ok
    let g := PoolGraph L n (Fin k)
    have law (o) : ImageLaw (F o) d r g :=
      ⟨fun a x e => ((w o).1 a x e).1,(w o).2.1,(w o).2.2⟩
    have bound (o x) (u : InsideTag (F o) (ImageTag g) x) : LevelAt x = n+1 := by
      obtain ⟨v,t⟩ := u
      exact ((w o).1 v x t).2
    exact ⟨ImageTag g,g,⟨.lists p d r g leg pos sz
      (by rintro _ _ ⟨o,e⟩; cases e; exact typed _ _ (sub o))
      (by rintro _ _ ⟨o,e⟩; cases e; exact recov _ _ (sub o))
      (by rintro _ _ ⟨o,e⟩; cases e; exact law o),n+1,fun o x u => (bound o x u).le⟩,
      fun _ _ b => list_slots (sup _ _ b) law fun o x a k =>
        (Nat.not_succ_le_self n) ((bound o x k).symm.le.trans ((h o x a).trans ge))⟩
  rintro l r b ⟨ll,m,h⟩ ⟨rr,k,e⟩ ⟨s,ban⟩ typed
  have ok : ∀ᶠ n in atTop, PairReady F n s b := by
    filter_upwards [eventually_ge_atTop (max m k)] with n ge
    refine ⟨?_,fun o => ban _ _ (sub o)⟩
    intro o v t i
    have u := typed _ _ (sub o) (v (.inl ())) (v (.inr ())) (by
      rwa [show AtTwo (v (.inl ())) (v (.inr ())) = v by funext a; cases a <;> rfl])
    rcases i with ⟨⟩|⟨⟩
    · exact (h o _ u.1).trans (le_trans (le_max_left _ _) ge)
    exact (e o _ u.2).trans (le_trans (le_max_right _ _) ge)
  obtain ⟨n,w⟩ := whole_pair A j fair b ok
  let g := PoolGraph L n TwoRoles
  have law (o) : ImageLaw (F o) b (ExactPair _) g :=
    ⟨fun a x t => ((w o).1 a x t).1,(w o).2.1,
      fun a c x y t u => ((w o).2.2 a c x y t u).trans (exact_pair _ a c).symm⟩
  refine ⟨ImageTag g,_,_,⟨.pairs l r b g ll rr
    ⟨s,by rintro _ _ ⟨o,w⟩; cases w; exact ban _ _ (sub o)⟩
    (by rintro _ _ ⟨o,w⟩; cases w; exact typed _ _ (sub o))
    (by rintro _ _ ⟨o,w⟩; cases w; exact law o),n+1,?_⟩,fun _ _ u => pair_slots (theory_image (sup _ _ u) law)⟩
  rintro o x ⟨v,t⟩
  exact ((w o).1 v x t).2.le

theorem pool_formation (fair : FairPool j) :
    SortFormation (PoolTheory (WholePool A j)) (PoolTags (WholePool A j)) :=
  formation_between A j fair _ (fun o => theory_contains _ o) fun _ _ e => e

theorem actual_formation (fair : FairPool j) :
    SortFormation (RealFamily (WholePool A j)) (PoolTags (WholePool A j)) :=
  formation_between A j fair _ (family_mem _)
    (by rintro _ _ ⟨o,e⟩; cases e; exact theory_contains _ o)

end
end SparseFO
